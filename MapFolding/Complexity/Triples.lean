import CslibFrontier.Computability.Complexity.Problems.ThreeSAT
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain

/-!
# Polynomial-time reduction from `ThreeSAT` to length-3 vector triples

We define satisfiability of `List (Vector (Nat × Bool) 3)` with the exact literal
semantics of `ThreeRows.Source.satisfiable`, equip it with the framed list encoding
of 3-literal products via the `Vector (Nat × Bool) 3 ≃ (Nat × Bool) × (Nat × Bool) × (Nat × Bool)`
view, and prove a parsimonious polynomial-time reduction `PolyTimeReducible` from
`Cslib.Complexity.ThreeSAT` (under `encCNF`) to this language.

Clauses of length 3 are converted directly without duplication, clauses of length 1 or 2
duplicate literals as needed, and formulas containing an empty clause or a clause of
length greater than 3 are mapped to a constant pair of contradictory triples.
-/

namespace MapFolding.Triples

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM

abbrev Clause := Vector (Nat × Bool) 3
abbrev Input := List Clause

def literal (s : Input) (j : Fin s.length) (i : Fin 3) : Nat × Bool := (s.get j).get i

def satisfiable (s : Input) : Prop :=
  ∃ v : Nat → Bool, ∀ j : Fin s.length, ∃ i : Fin 3,
    v (literal s j i).1 = (literal s j i).2

/-- Satisfaction of a triple formula `s` by a fixed truth assignment `v`. -/
def satisfies (v : Nat → Bool) (s : Input) : Prop :=
  ∀ j : Fin s.length, ∃ i : Fin 3, v (literal s j i).1 = (literal s j i).2

theorem satisfiable_iff (s : Input) : satisfiable s ↔ ∃ v : Nat → Bool, satisfies v s :=
  Iff.rfl

/-- The decision problem of satisfiable `List (Vector (Nat × Bool) 3)` formulas. -/
def language : Set Input := {s | satisfiable s}

theorem mem_language {s : Input} : s ∈ language ↔ satisfiable s :=
  Iff.rfl

/-! ### Encoding via the 3-tuple view of `Vector (Nat × Bool) 3` -/

/-- Literal encoding matching `encCNF`. -/
def encLiteral : (Nat × Bool) ↪ List Bool :=
  encProd encNat encBool

/-- Encoding of three literals as a nested product. -/
def encTriple : ((Nat × Bool) × (Nat × Bool) × (Nat × Bool)) ↪ List Bool :=
  encProd encLiteral (encProd encLiteral encLiteral)

/-- View a length-3 vector clause as a nested triple of literals. -/
def toTriple (c : Clause) : (Nat × Bool) × (Nat × Bool) × (Nat × Bool) :=
  (c.get 0, c.get 1, c.get 2)

/-- Build a length-3 vector clause from a nested triple of literals. -/
def ofTriple (t : (Nat × Bool) × (Nat × Bool) × (Nat × Bool)) : Clause :=
  #v[t.1, t.2.1, t.2.2]

@[simp] theorem toTriple_ofTriple (t : (Nat × Bool) × (Nat × Bool) × (Nat × Bool)) :
    toTriple (ofTriple t) = t := rfl

@[simp] theorem ofTriple_get_zero (a b d : Nat × Bool) :
    (ofTriple (a, b, d)).get 0 = a := rfl

@[simp] theorem ofTriple_get_one (a b d : Nat × Bool) :
    (ofTriple (a, b, d)).get 1 = b := rfl

@[simp] theorem ofTriple_get_two (a b d : Nat × Bool) :
    (ofTriple (a, b, d)).get 2 = d := rfl

@[simp] theorem ofTriple_toTriple (c : Clause) :
    ofTriple (toTriple c) = c := by
  apply Vector.ext
  intro i hi
  match i, hi with
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl

/-- Equivalence between `Vector (Nat × Bool) 3` and nested triples of literals. -/
def clauseEquiv : Clause ≃ (Nat × Bool) × (Nat × Bool) × (Nat × Bool) where
  toFun := toTriple
  invFun := ofTriple
  left_inv := ofTriple_toTriple
  right_inv := toTriple_ofTriple

/-- Clause encoding induced by the 3-tuple view. -/
def encClause : Clause ↪ List Bool :=
  clauseEquiv.toEmbedding.trans encTriple

/-- Framed list encoding of `List (Vector (Nat × Bool) 3)`. -/
def encInput : Input ↪ List Bool :=
  encList encClause

@[simp] theorem encClause_apply (c : Clause) : encClause c = encTriple (toTriple c) := rfl

@[simp] theorem encClause_ofTriple (t : (Nat × Bool) × (Nat × Bool) × (Nat × Bool)) :
    encClause (ofTriple t) = encTriple t := rfl

@[fun_prop]
theorem computableInPolyTime_toTriple :
    ComputableInPolyTime toTriple encClause encTriple :=
  ComputableInPolyTime.of_eq fun _ => rfl

@[fun_prop]
theorem computableInPolyTime_ofTriple :
    ComputableInPolyTime ofTriple encTriple encClause :=
  ComputableInPolyTime.of_eq fun _ => rfl

/-! ### Reduction from `ThreeSAT` -/

/-- Canonical unsatisfiable formula consisting of two contradictory triples:
`(x₀ ∨ x₀ ∨ x₀) ∧ (¬x₀ ∨ ¬x₀ ∨ ¬x₀)`. -/
def contradiction : Input :=
  [ofTriple ((0, true), (0, true), (0, true)),
   ofTriple ((0, false), (0, false), (0, false))]

theorem not_satisfies_contradiction (v : Nat → Bool) : ¬ satisfies v contradiction := by
  intro h
  obtain ⟨i0, hi0⟩ := h ⟨0, by decide⟩
  obtain ⟨i1, hi1⟩ := h ⟨1, by decide⟩
  have ht : v 0 = true := by
    fin_cases i0
    · exact hi0
    · exact hi0
    · exact hi0
  have hf : v 0 = false := by
    fin_cases i1
    · exact hi1
    · exact hi1
    · exact hi1
  rw [ht] at hf
  exact Bool.noConfusion hf

theorem not_satisfiable_contradiction : ¬ satisfiable contradiction :=
  fun ⟨v, hv⟩ => not_satisfies_contradiction v hv

/-- Convert a clause of length 1, 2, or 3 into a `Vector (Nat × Bool) 3` by duplicating
the last literal only when the clause has fewer than 3 literals. Clauses of length 3
are copied directly without duplication. -/
def padClause (c : Cslib.Logic.PL.Clause ℕ) : Clause :=
  let l0 := c.getD 0 (0, false)
  let l1 := if c.length = 1 then l0 else c.getD 1 (0, false)
  let l2 := if c.length = 3 then c.getD 2 (0, false) else l1
  ofTriple (l0, l1, l2)

@[simp] theorem padClause_three (a b d : Nat × Bool) :
    padClause [a, b, d] = #v[a, b, d] := rfl

@[simp] theorem padClause_two (a b : Nat × Bool) :
    padClause [a, b] = #v[a, b, b] := rfl

@[simp] theorem padClause_one (a : Nat × Bool) :
    padClause [a] = #v[a, a, a] := rfl

/-- Check whether every clause is nonempty and has at most 3 literals. -/
def validFormula (φ : CNF ℕ) : Bool :=
  φ.all fun c => decide (1 ≤ c.length) && decide (c.length ≤ 3)

theorem validFormula_eq_true_iff (φ : CNF ℕ) :
    validFormula φ = true ↔ ∀ c ∈ φ, 1 ≤ c.length ∧ c.length ≤ 3 := by
  simp [validFormula]

/-- Direct parsimonious reduction from `ThreeSAT` to `List (Vector (Nat × Bool) 3)`. -/
def ofThreeSAT (φ : CNF ℕ) : Input :=
  if validFormula φ then φ.map padClause else contradiction

theorem ofThreeSAT_of_valid {φ : CNF ℕ} (h : ∀ c ∈ φ, 1 ≤ c.length ∧ c.length ≤ 3) :
    ofThreeSAT φ = φ.map padClause := by
  simp [ofThreeSAT, (validFormula_eq_true_iff φ).2 h]

theorem ofThreeSAT_of_exact_three {φ : CNF ℕ} (h : ∀ c ∈ φ, c.length = 3) :
    ofThreeSAT φ = φ.map padClause :=
  ofThreeSAT_of_valid fun c hc => by have := h c hc; omega

theorem length_ofThreeSAT_of_valid {φ : CNF ℕ} (h : ∀ c ∈ φ, 1 ≤ c.length ∧ c.length ≤ 3) :
    (ofThreeSAT φ).length = φ.length := by
  rw [ofThreeSAT_of_valid h, List.length_map]

theorem toList_ofThreeSAT_of_exact_three {φ : CNF ℕ} (h : ∀ c ∈ φ, c.length = 3) :
    (ofThreeSAT φ).map (fun c => [c.get 0, c.get 1, c.get 2]) = φ := by
  rw [ofThreeSAT_of_exact_three h, List.map_map]
  simpa using List.map_congr_left (f := (fun c => [c.get 0, c.get 1, c.get 2]) ∘ padClause)
    (g := id) fun c hc => by
      have hlen := h c hc
      rcases c with _ | ⟨a, _ | ⟨b, _ | ⟨d, _ | ⟨e, t⟩⟩⟩⟩
      · simp at hlen
      · simp at hlen
      · simp at hlen
      · rfl
      · simp at hlen

/-! ### Semantics and parsimony -/

theorem clause_eval_iff_padClause (v : Nat → Bool) {c : Cslib.Logic.PL.Clause ℕ}
    (h1 : 1 ≤ c.length) (h3 : c.length ≤ 3) :
    c.eval v = true ↔ ∃ i : Fin 3, v ((padClause c).get i).1 = ((padClause c).get i).2 := by
  rcases c with _ | ⟨a, _ | ⟨b, _ | ⟨d, _ | ⟨e, t⟩⟩⟩⟩
  · simp at h1
  · constructor
    · intro h
      rw [Clause.eval_eq_true_iff] at h
      rcases h with ⟨l, hl, hlv⟩
      simp only [List.mem_singleton] at hl
      subst hl
      exact ⟨0, hlv⟩
    · rintro ⟨i, hi⟩
      rw [Clause.eval_eq_true_iff]
      refine ⟨a, List.mem_cons_self, ?_⟩
      fin_cases i
      · exact hi
      · exact hi
      · exact hi
  · constructor
    · intro h
      rw [Clause.eval_eq_true_iff] at h
      rcases h with ⟨l, hl, hlv⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl
      · exact ⟨0, hlv⟩
      · exact ⟨1, hlv⟩
    · rintro ⟨i, hi⟩
      rw [Clause.eval_eq_true_iff]
      fin_cases i
      · exact ⟨a, List.mem_cons_self, hi⟩
      · exact ⟨b, List.mem_cons_of_mem _ List.mem_cons_self, hi⟩
      · exact ⟨b, List.mem_cons_of_mem _ List.mem_cons_self, hi⟩
  · constructor
    · intro h
      rw [Clause.eval_eq_true_iff] at h
      rcases h with ⟨l, hl, hlv⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl | rfl
      · exact ⟨0, hlv⟩
      · exact ⟨1, hlv⟩
      · exact ⟨2, hlv⟩
    · rintro ⟨i, hi⟩
      rw [Clause.eval_eq_true_iff]
      fin_cases i
      · exact ⟨a, List.mem_cons_self, hi⟩
      · exact ⟨b, List.mem_cons_of_mem _ List.mem_cons_self, hi⟩
      · exact ⟨d, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self), hi⟩
  · simp at h3
    omega

/-- Parsimony: on every 3-CNF formula (including ones containing an empty clause),
`ofThreeSAT` preserves the exact set of satisfying truth assignments `v : Nat → Bool`. -/
theorem satisfies_ofThreeSAT_iff (v : Nat → Bool) {φ : CNF ℕ} (h3 : ∀ c ∈ φ, c.length ≤ 3) :
    satisfies v (ofThreeSAT φ) ↔ φ.eval v = true := by
  by_cases hv : validFormula φ = true
  · have hvalid := (validFormula_eq_true_iff φ).1 hv
    have hof : ofThreeSAT φ = φ.map padClause := by simp [ofThreeSAT, hv]
    rw [hof, CNF.eval_eq_true_iff]
    constructor
    · intro hsat c hc
      obtain ⟨j, rfl⟩ := List.mem_iff_get.1 hc
      have hj : (φ.get j).eval v = true :=
        (clause_eval_iff_padClause v (hvalid _ hc).1 (hvalid _ hc).2).2 <| by
          simpa [satisfies, literal] using hsat ⟨j.1, by simp⟩
      exact hj
    · intro heval j
      have hjlt : j.1 < φ.length := by simpa using j.2
      have hmem : φ.get ⟨j.1, hjlt⟩ ∈ φ := List.get_mem φ ⟨j.1, hjlt⟩
      have hc := heval _ hmem
      have hpad := (clause_eval_iff_padClause v (hvalid _ hmem).1 (hvalid _ hmem).2).1 hc
      simpa [literal] using hpad
  · have hnotvalid : ¬ ∀ c ∈ φ, 1 ≤ c.length ∧ c.length ≤ 3 := by
      rwa [← validFormula_eq_true_iff]
    have hof : ofThreeSAT φ = contradiction := by simp [ofThreeSAT, hv]
    rw [hof]
    refine iff_of_false (not_satisfies_contradiction v) ?_
    intro heval
    apply hnotvalid
    intro c hc
    refine ⟨?_, h3 c hc⟩
    cases c with
    | nil =>
      have := (CNF.eval_eq_true_iff v φ).1 heval [] hc
      simp at this
    | cons _ _ => simp

theorem mem_language_ofThreeSAT_iff (φ : CNF ℕ) :
    ofThreeSAT φ ∈ language ↔ φ ∈ ThreeSAT := by
  by_cases hv : validFormula φ = true
  · have hvalid := (validFormula_eq_true_iff φ).1 hv
    have h3 : ∀ c ∈ φ, c.length ≤ 3 := fun c hc => (hvalid c hc).2
    constructor
    · rintro ⟨v, hv'⟩
      exact ⟨h3, v, (satisfies_ofThreeSAT_iff v h3).1 hv'⟩
    · rintro ⟨_, v, hv'⟩
      exact ⟨v, (satisfies_ofThreeSAT_iff v h3).2 hv'⟩
  · have hof : ofThreeSAT φ = contradiction := by simp [ofThreeSAT, hv]
    rw [mem_language, hof]
    refine iff_of_false not_satisfiable_contradiction ?_
    rintro ⟨h3, v, heval⟩
    apply hv
    rw [validFormula_eq_true_iff]
    intro c hc
    refine ⟨?_, h3 c hc⟩
    cases c with
    | nil =>
      have := (CNF.eval_eq_true_iff v φ).1 heval [] hc
      simp at this
    | cons _ _ => simp

theorem satisfiable_ofThreeSAT_iff (φ : CNF ℕ) :
    satisfiable (ofThreeSAT φ) ↔ φ ∈ ThreeSAT :=
  mem_language_ofThreeSAT_iff φ

/-! ### Polynomial-time computability and reduction -/

private theorem computableInPolyTime_literalAt (i : ℕ) :
    ComputableInPolyTime (fun c : Cslib.Logic.PL.Clause ℕ => c.getD i (0, false))
      (encList encLiteral) encLiteral :=
  ComputableInPolyTime.listGetDWithInput
    (ComputableInPolyTime.id' (encIn := encList encLiteral))
    (ComputableInPolyTime.const i) (0, false)

@[fun_prop]
theorem computableInPolyTime_padClause :
    ComputableInPolyTime padClause (encList encLiteral) encClause := by
  have hlen : ComputableInPolyTime (fun c : Cslib.Logic.PL.Clause ℕ => c.length)
      (encList encLiteral) encUnary :=
    ComputableInPolyTime.length_list encLiteral
  have h0 := computableInPolyTime_literalAt 0
  have h1raw := computableInPolyTime_literalAt 1
  have h2raw := computableInPolyTime_literalAt 2
  have heq1 : ComputableInPolyTime (fun c : Cslib.Logic.PL.Clause ℕ => decide (c.length = 1))
      (encList encLiteral) encBool :=
    ComputableInPolyTime.decide_eq' hlen (ComputableInPolyTime.const 1)
  have heq3 : ComputableInPolyTime (fun c : Cslib.Logic.PL.Clause ℕ => decide (c.length = 3))
      (encList encLiteral) encBool :=
    ComputableInPolyTime.decide_eq' hlen (ComputableInPolyTime.const 3)
  have h1 : ComputableInPolyTime
      (fun c : Cslib.Logic.PL.Clause ℕ => if c.length = 1 then c.getD 0 (0, false) else c.getD 1 (0, false))
      (encList encLiteral) encLiteral := by
    simpa only [decide_eq_true_eq] using ComputableInPolyTime.ite' heq1 h0 h1raw
  have h2 : ComputableInPolyTime
      (fun c : Cslib.Logic.PL.Clause ℕ =>
        if c.length = 3 then c.getD 2 (0, false)
        else if c.length = 1 then c.getD 0 (0, false) else c.getD 1 (0, false))
      (encList encLiteral) encLiteral := by
    simpa only [decide_eq_true_eq] using ComputableInPolyTime.ite' heq3 h2raw h1
  exact computableInPolyTime_ofTriple.comp (h0.prod (h1.prod h2))

@[fun_prop]
theorem computableInPolyTime_validFormula :
    ComputableInPolyTime validFormula encCNF encBool := by
  unfold validFormula encCNF
  fun_prop

@[fun_prop]
theorem computableInPolyTime_ofThreeSAT :
    ComputableInPolyTime ofThreeSAT encCNF encInput := by
  unfold ofThreeSAT encInput
  exact ComputableInPolyTime.ite' computableInPolyTime_validFormula
    (ComputableInPolyTime.map computableInPolyTime_padClause)
    (ComputableInPolyTime.const contradiction)

/-- Genuine `cslib-frontier` polynomial-time many-one reduction from `ThreeSAT` (under `encCNF`)
to satisfiability of `List (Vector (Nat × Bool) 3)` (under `encInput`). -/
theorem polyTimeReducible_ThreeSAT_language :
    PolyTimeReducible encCNF encInput ThreeSAT language :=
  ⟨ofThreeSAT, computableInPolyTime_ofThreeSAT,
    fun φ => (mem_language_ofThreeSAT_iff φ).symm⟩

/-- Satisfiability of `List (Vector (Nat × Bool) 3)` is `NP`-hard under `encInput`. -/
theorem language_npHard : NPHard encInput language :=
  ThreeSAT_npHard.trans polyTimeReducible_ThreeSAT_language

end MapFolding.Triples
