import CslibFrontier.Logics.Propositional.CNF.Horn
import MapFolding.Horn

/-! Explicit compilation from `MapFolding.HiddenTree.Horn` to `Cslib.Logic.PL.CNF`
Horn clauses.

For any `HiddenTree.Oracles vertices ports` (representing one opening), this module
materializes the finite propositional definite Horn theory over `Atom vertices ports`:

* `branchClauses o`: for each eligible neighbor pair `(v, u)` with `separate v u = some p`,
  `separate u v = some q`, `active u q = true`, and `edgeGuard o v u q = true`, the clause
  `(⋀_{r ≠ q, active u r} B(u, r)) → B(v, p)`.
* `rootClauses o`: for each valid root `v` with `rootOK v = true`, the clause
  `(⋀_{active v p} B(v, p)) → Accept`.
* `toCNF o`: `branchClauses o ++ rootClauses o`.
* `refutationCNF o`: `[(.accept, false)] :: toCNF o`, asserting the theory together with
  `¬Accept`.

We prove:
* every emitted clause and formula is syntactically Horn (`CNF.IsHorn`);
* a Boolean valuation `σ : Atom vertices ports → Bool` satisfies `toCNF o` if and only if
  its `Prop`-valued view `valuationToInterpretation σ` satisfies `IsModel o`;
* `HiddenTree.solve o = true ↔ ¬ (refutationCNF o).Satisfiable` (using a constructive
  well-founded evaluator `branchBool` to witness the least Boolean model when
  `solve o = false`);
* functorial relabeling helpers `toCNFMap` / `refutationCNFMap` for embedding one opening
  into an arbitrary target variable type `V`. -/

namespace MapFolding.HiddenTree.Horn

open Cslib.Logic.PL

/-! ### Generic Horn and relabeling helpers -/

section GenericHorn

variable {V W U : Type*}

/-- Every definite implication clause `h₁ ∧ ⋯ ∧ hₙ → c` is Horn. -/
theorem clause_isHorn_imp (hyps : List V) (concl : V) :
    (Clause.imp hyps concl).IsHorn := by
  simp [Clause.IsHorn, Clause.imp, Clause.impLits, List.filter_append, List.filter_map,
    Function.comp_def, Std.Internal.Sat.Literal.negate]

/-- A negative unit clause `¬v` is Horn. -/
theorem clause_isHorn_negUnit (v : V) :
    Clause.IsHorn [(v, false)] := by
  simp [Clause.IsHorn]

/-- Relabeling preserves and reflects Horn clause syntax. -/
theorem clause_isHorn_relabel (f : V → W) (c : Clause V) :
    (c.relabel f).IsHorn ↔ c.IsHorn := by
  simp [Clause.IsHorn, Clause.relabel, List.filter_map, Function.comp_def]

/-- Relabeling preserves and reflects Horn CNF syntax. -/
theorem cnf_isHorn_relabel (f : V → W) (φ : CNF V) :
    (φ.relabel f).IsHorn ↔ φ.IsHorn := by
  simp [CNF.IsHorn, CNF.relabel, clause_isHorn_relabel]

/-- Composition law for clause relabeling. -/
@[simp] theorem clause_relabel_comp (g : W → U) (f : V → W) (c : Clause V) :
    (c.relabel f).relabel g = c.relabel (g ∘ f) := by
  simp only [Clause.relabel, List.map_map]
  rfl

/-- Composition law for CNF relabeling. -/
@[simp] theorem cnf_relabel_comp (g : W → U) (f : V → W) (φ : CNF V) :
    (φ.relabel f).relabel g = φ.relabel (g ∘ f) := by
  simp only [CNF.relabel, List.map_map]
  congr 1
  funext c
  exact clause_relabel_comp g f c

/-- The empty CNF formula is Horn. -/
theorem cnf_isHorn_nil : CNF.IsHorn ([] : CNF V) := by
  intro c hc
  cases hc

/-- Adding a clause preserves Horn syntax iff the clause and tail are Horn. -/
theorem cnf_isHorn_cons {c : Clause V} {φ : CNF V} :
    CNF.IsHorn (c :: φ) ↔ c.IsHorn ∧ φ.IsHorn := by
  simp [CNF.IsHorn]

/-- Concatenating two CNF formulas preserves Horn syntax iff both are Horn. -/
theorem cnf_isHorn_append {φ ψ : CNF V} :
    CNF.IsHorn (φ ++ ψ) ↔ φ.IsHorn ∧ ψ.IsHorn := by
  simp [CNF.IsHorn, or_imp, forall_and]

/-- A `flatMap` of CNF blocks is Horn iff every emitted block is Horn. -/
theorem cnf_isHorn_flatMap {ι : Type*} {xs : List ι} {g : ι → CNF V} :
    CNF.IsHorn (xs.flatMap g) ↔ ∀ x ∈ xs, (g x).IsHorn := by
  simp only [CNF.IsHorn, List.mem_flatMap, forall_exists_index, and_imp]
  exact ⟨fun h x hx c hc => h c x hx hc, fun h c x hx hc => h x hx c hc⟩

end GenericHorn

/-! ### Compiling one opening to Horn CNF over `Atom vertices ports` -/

variable {vertices ports : Nat}

/-- View a Boolean valuation on Horn atoms as a `Prop`-valued `Interpretation`. -/
def valuationToInterpretation (σ : Atom vertices ports → Bool) :
    Interpretation vertices ports :=
  fun a => σ a = true

/-- Computable Boolean test for `EligibleNeighbor`. -/
def eligibleNeighborBool (o : Oracles vertices ports) (v u : Fin vertices)
    (p q : Fin ports) : Bool :=
  (o.separate v u == some p) &&
  (o.separate u v == some q) &&
  o.active u q &&
  edgeGuard o v u q

theorem eligibleNeighborBool_eq_true_iff (o : Oracles vertices ports)
    (v u : Fin vertices) (p q : Fin ports) :
    eligibleNeighborBool o v u p q = true ↔ EligibleNeighbor o v u p q := by
  simp [eligibleNeighborBool, EligibleNeighbor, Bool.and_eq_true, and_assoc]

/-- Active ports of `u` distinct from `q`, as branch atoms. -/
def branchPremises (o : Oracles vertices ports) (u : Fin vertices) (q : Fin ports) :
    List (Atom vertices ports) :=
  ((List.finRange ports).filter fun r => (r != q) && o.active u r).map (.branch u)

theorem mem_branchPremises_iff (o : Oracles vertices ports)
    (u : Fin vertices) (q : Fin ports) (a : Atom vertices ports) :
    a ∈ branchPremises o u q ↔
      ∃ r, r ≠ q ∧ o.active u r = true ∧ a = .branch u r := by
  simp only [branchPremises, List.mem_map, List.mem_filter, List.mem_finRange, true_and,
    Bool.and_eq_true, bne_iff_ne]
  constructor
  · rintro ⟨r, ⟨hne, hact⟩, rfl⟩
    exact ⟨r, hne, hact, rfl⟩
  · rintro ⟨r, hne, hact, rfl⟩
    exact ⟨r, ⟨hne, hact⟩, rfl⟩

/-- Definite Horn clause `(⋀_{r ≠ q, active u r} B(u, r)) → B(v, p)`. -/
def branchClause (o : Oracles vertices ports) (v u : Fin vertices)
    (p q : Fin ports) : Clause (Atom vertices ports) :=
  Clause.imp (branchPremises o u q) (.branch v p)

theorem branchClause_isHorn (o : Oracles vertices ports)
    (v u : Fin vertices) (p q : Fin ports) :
    (branchClause o v u p q).IsHorn :=
  clause_isHorn_imp _ _

theorem eval_branchClause_eq_true_iff (o : Oracles vertices ports)
    (σ : Atom vertices ports → Bool) (v u : Fin vertices) (p q : Fin ports) :
    (branchClause o v u p q).eval σ = true ↔
      ((∀ r, r ≠ q → o.active u r = true → σ (.branch u r) = true) →
        σ (.branch v p) = true) := by
  rw [branchClause, Clause.eval_imp]
  refine imp_congr_left ?_
  constructor
  · intro h r hne hact
    exact h (.branch u r) ((mem_branchPremises_iff o u q _).mpr ⟨r, hne, hact, rfl⟩)
  · intro h a ha
    obtain ⟨r, hne, hact, rfl⟩ := (mem_branchPremises_iff o u q a).mp ha
    exact h r hne hact

/-- Active ports of `v`, as branch atoms. -/
def rootPremises (o : Oracles vertices ports) (v : Fin vertices) :
    List (Atom vertices ports) :=
  ((List.finRange ports).filter fun p => o.active v p).map (.branch v)

theorem mem_rootPremises_iff (o : Oracles vertices ports)
    (v : Fin vertices) (a : Atom vertices ports) :
    a ∈ rootPremises o v ↔ ∃ p, o.active v p = true ∧ a = .branch v p := by
  simp only [rootPremises, List.mem_map, List.mem_filter, List.mem_finRange, true_and]
  constructor
  · rintro ⟨p, hact, rfl⟩
    exact ⟨p, hact, rfl⟩
  · rintro ⟨p, hact, rfl⟩
    exact ⟨p, hact, rfl⟩

/-- Definite Horn clause `(⋀_{active v p} B(v, p)) → Accept`. -/
def rootClause (o : Oracles vertices ports) (v : Fin vertices) :
    Clause (Atom vertices ports) :=
  Clause.imp (rootPremises o v) .accept

theorem rootClause_isHorn (o : Oracles vertices ports) (v : Fin vertices) :
    (rootClause o v).IsHorn :=
  clause_isHorn_imp _ _

theorem eval_rootClause_eq_true_iff (o : Oracles vertices ports)
    (σ : Atom vertices ports → Bool) (v : Fin vertices) :
    (rootClause o v).eval σ = true ↔
      ((∀ p, o.active v p = true → σ (.branch v p) = true) →
        σ .accept = true) := by
  rw [rootClause, Clause.eval_imp]
  refine imp_congr_left ?_
  constructor
  · intro h p hact
    exact h (.branch v p) ((mem_rootPremises_iff o v _).mpr ⟨p, hact, rfl⟩)
  · intro h a ha
    obtain ⟨p, hact, rfl⟩ := (mem_rootPremises_iff o v a).mp ha
    exact h p hact

/-- Explicit finite list of branch Horn clauses for all eligible neighbor pairs. -/
def branchClauses (o : Oracles vertices ports) : CNF (Atom vertices ports) :=
  (List.finRange vertices).flatMap fun v =>
    (List.finRange vertices).flatMap fun u =>
      match o.separate v u, o.separate u v with
      | some p, some q =>
        if o.active u q && edgeGuard o v u q then
          [branchClause o v u p q]
        else []
      | _, _ => []

theorem mem_branchClauses_iff (o : Oracles vertices ports)
    (c : Clause (Atom vertices ports)) :
    c ∈ branchClauses o ↔
      ∃ v u p q, EligibleNeighbor o v u p q ∧ c = branchClause o v u p q := by
  simp only [branchClauses, List.mem_flatMap, List.mem_finRange, true_and]
  constructor
  · rintro ⟨v, u, hc⟩
    cases hsep1 : o.separate v u with
    | none => simp [hsep1] at hc
    | some p =>
      cases hsep2 : o.separate u v with
      | none => simp [hsep1, hsep2] at hc
      | some q =>
        simp only [hsep1, hsep2] at hc
        by_cases hok : (o.active u q && edgeGuard o v u q) = true
        · simp only [hok, ↓reduceIte, List.mem_singleton] at hc
          obtain ⟨hact, hguard⟩ := Bool.and_eq_true_iff.mp hok
          exact ⟨v, u, p, q, ⟨hsep1, hsep2, hact, hguard⟩, hc⟩
        · simp [hok] at hc
  · rintro ⟨v, u, p, q, ⟨hsep1, hsep2, hact, hguard⟩, rfl⟩
    exact ⟨v, u, by simp [hsep1, hsep2, hact, hguard]⟩

theorem branchClauses_isHorn (o : Oracles vertices ports) :
    (branchClauses o).IsHorn := by
  intro c hc
  obtain ⟨v, u, p, q, _, rfl⟩ := (mem_branchClauses_iff o c).mp hc
  exact branchClause_isHorn o v u p q

theorem eval_branchClauses_eq_true_iff (o : Oracles vertices ports)
    (σ : Atom vertices ports → Bool) :
    (branchClauses o).eval σ = true ↔
      ∀ {v u : Fin vertices} {p q : Fin ports},
        EligibleNeighbor o v u p q →
        (∀ r, r ≠ q → o.active u r = true → σ (.branch u r) = true) →
        σ (.branch v p) = true := by
  rw [CNF.eval_eq_true_iff]
  constructor
  · intro h v u p q helig
    have hc : (branchClause o v u p q).eval σ = true :=
      h _ ((mem_branchClauses_iff o _).mpr ⟨v, u, p, q, helig, rfl⟩)
    exact (eval_branchClause_eq_true_iff o σ v u p q).mp hc
  · intro h c hc
    obtain ⟨v, u, p, q, helig, rfl⟩ := (mem_branchClauses_iff o c).mp hc
    exact (eval_branchClause_eq_true_iff o σ v u p q).mpr (h helig)

/-- Explicit finite list of root Horn clauses for all valid roots `v`. -/
def rootClauses (o : Oracles vertices ports) : CNF (Atom vertices ports) :=
  ((List.finRange vertices).filter fun v => o.rootOK v).map (rootClause o)

theorem mem_rootClauses_iff (o : Oracles vertices ports)
    (c : Clause (Atom vertices ports)) :
    c ∈ rootClauses o ↔ ∃ v, o.rootOK v = true ∧ c = rootClause o v := by
  simp only [rootClauses, List.mem_map, List.mem_filter, List.mem_finRange, true_and]
  constructor
  · rintro ⟨v, hroot, rfl⟩
    exact ⟨v, hroot, rfl⟩
  · rintro ⟨v, hroot, rfl⟩
    exact ⟨v, hroot, rfl⟩

theorem rootClauses_isHorn (o : Oracles vertices ports) :
    (rootClauses o).IsHorn := by
  intro c hc
  obtain ⟨v, _, rfl⟩ := (mem_rootClauses_iff o c).mp hc
  exact rootClause_isHorn o v

theorem eval_rootClauses_eq_true_iff (o : Oracles vertices ports)
    (σ : Atom vertices ports → Bool) :
    (rootClauses o).eval σ = true ↔
      ∀ {v : Fin vertices},
        o.rootOK v = true →
        (∀ p, o.active v p = true → σ (.branch v p) = true) →
        σ .accept = true := by
  rw [CNF.eval_eq_true_iff]
  constructor
  · intro h v hroot
    have hc : (rootClause o v).eval σ = true :=
      h _ ((mem_rootClauses_iff o _).mpr ⟨v, hroot, rfl⟩)
    exact (eval_rootClause_eq_true_iff o σ v).mp hc
  · intro h c hc
    obtain ⟨v, hroot, rfl⟩ := (mem_rootClauses_iff o c).mp hc
    exact (eval_rootClause_eq_true_iff o σ v).mpr (h hroot)

/-- The finite definite Horn CNF encoding the branch and root rules of `o`. -/
def toCNF (o : Oracles vertices ports) : CNF (Atom vertices ports) :=
  branchClauses o ++ rootClauses o

theorem toCNF_isHorn (o : Oracles vertices ports) : (toCNF o).IsHorn :=
  cnf_isHorn_append.mpr ⟨branchClauses_isHorn o, rootClauses_isHorn o⟩

/-- A Boolean valuation satisfies `toCNF o` if and only if its `Prop`-valued
interpretation is a model of the abstract Horn theory `IsModel o`. -/
theorem eval_toCNF_eq_true_iff_isModel (o : Oracles vertices ports)
    (σ : Atom vertices ports → Bool) :
    (toCNF o).eval σ = true ↔ IsModel o (valuationToInterpretation σ) := by
  rw [toCNF, CNF.eval_append, Bool.and_eq_true, eval_branchClauses_eq_true_iff,
    eval_rootClauses_eq_true_iff]
  constructor
  · rintro ⟨hbranch, hroot⟩
    exact ⟨hbranch, hroot⟩
  · intro hM
    exact ⟨hM.branchRule, hM.rootRule⟩

/-- Negative unit clause asserting `¬Accept`. -/
def negAcceptClause (vertices ports : Nat) : Clause (Atom vertices ports) :=
  [(.accept, false)]

theorem negAcceptClause_isHorn (vertices ports : Nat) :
    (negAcceptClause vertices ports).IsHorn :=
  clause_isHorn_negUnit (Atom.accept : Atom vertices ports)

@[simp] theorem eval_negAcceptClause (σ : Atom vertices ports → Bool) :
    (negAcceptClause vertices ports).eval σ = !σ .accept := by
  cases h : σ .accept <;> simp [negAcceptClause, Clause.eval, Literal.eval, h]

theorem eval_negAcceptClause_eq_true_iff (σ : Atom vertices ports → Bool) :
    (negAcceptClause vertices ports).eval σ = true ↔ σ .accept = false := by
  simp

/-- The finite Horn CNF `T(o) ∪ {¬Accept}` obtained by adding the negative accept
unit clause to `toCNF o`. -/
def refutationCNF (o : Oracles vertices ports) : CNF (Atom vertices ports) :=
  negAcceptClause vertices ports :: toCNF o

theorem refutationCNF_isHorn (o : Oracles vertices ports) :
    (refutationCNF o).IsHorn :=
  cnf_isHorn_cons.mpr ⟨negAcceptClause_isHorn vertices ports, toCNF_isHorn o⟩

theorem eval_refutationCNF_eq_true_iff (o : Oracles vertices ports)
    (σ : Atom vertices ports → Bool) :
    (refutationCNF o).eval σ = true ↔
      IsModel o (valuationToInterpretation σ) ∧ σ .accept = false := by
  rw [refutationCNF, CNF.eval_cons, Bool.and_eq_true, eval_negAcceptClause_eq_true_iff,
    eval_toCNF_eq_true_iff_isModel, and_comm]

/-! ### Constructive least Boolean model and refutation completeness -/

/-- Constructive Boolean evaluator for `Branch o s`, defined by well-founded
recursion on `o.rank s`. -/
def branchBool (o : Oracles vertices ports) (s : State vertices ports) : Bool :=
  (List.finRange vertices).any fun u =>
    match _hsep1 : o.separate s.1 u, _hsep2 : o.separate u s.1 with
    | some p, some q =>
      if _hp : p = s.2 then
        if _hact : o.active u q = true then
          if edgeGuard o s.1 u q then
            (List.finRange ports).all fun r =>
              if _hne : r ≠ q then
                if _har : o.active u r = true then
                  branchBool o (u, r)
                else true
              else true
          else false
        else false
      else false
    | _, _ => false
termination_by o.rank s
decreasing_by
  exact o.decreases (_hp ▸ _hsep1) _hsep2 _hact _har _hne

theorem branchBool_eq_true_iff (o : Oracles vertices ports) (s : State vertices ports) :
    branchBool o s = true ↔ Branch o s := by
  constructor
  · induction s using (measure o.rank).wf.induction with
    | h s ih =>
      intro hval
      rw [branchBool] at hval
      simp only [List.any_eq_true, List.mem_finRange, true_and] at hval
      obtain ⟨u, hu⟩ := hval
      split at hu
      next p q hsep1 hsep2 =>
        split at hu
        next hp =>
          split at hu
          next hact =>
            split at hu
            next hguard =>
              simp only [List.all_eq_true, List.mem_finRange, true_implies] at hu
              have hprem : ∀ r, r ≠ q → o.active u r = true →
                  leastInterpretation o (.branch u r) := by
                intro r hne har
                have hrec : branchBool o (u, r) = true := by
                  simpa [hne, har] using hu r
                exact ih (u, r) (o.decreases (hp ▸ hsep1) hsep2 hact har hne) hrec
              exact (leastInterpretation_isModel o).branchRule
                ⟨hp ▸ hsep1, hsep2, hact, hguard⟩ hprem
            next => contradiction
          next => contradiction
        next => contradiction
      next => contradiction
  · intro h
    induction h with
    | @leaf v u p q out back act closed leafE =>
      rw [branchBool]
      simp only [List.any_eq_true, List.mem_finRange, true_and]
      refine ⟨u, ?_⟩
      have hother : hasOtherActive o u q = false :=
        (hasOtherActive_eq_false_iff o u q).mpr closed
      have hguard : edgeGuard o v u q = true := by
        simp [edgeGuard, hother, leafE]
      split
      · next p' q' hsep1 hsep2 =>
        rw [out] at hsep1; cases hsep1
        rw [back] at hsep2; cases hsep2
        simp only [↓reduceDIte, act, hguard, ↓reduceIte, List.all_eq_true,
          List.mem_finRange, true_implies]
        intro r
        split
        · next hne =>
          split
          · next har =>
            rw [closed r hne] at har
            contradiction
          · rfl
        · rfl
      · simp_all
    | @join v u p q out back act openE nonempty _ ih =>
      rw [branchBool]
      simp only [List.any_eq_true, List.mem_finRange, true_and]
      refine ⟨u, ?_⟩
      have hother : hasOtherActive o u q = true :=
        (hasOtherActive_eq_true_iff o u q).mpr nonempty
      have hguard : edgeGuard o v u q = true := by
        simp [edgeGuard, hother, openE]
      split
      · next p' q' hsep1 hsep2 =>
        rw [out] at hsep1; cases hsep1
        rw [back] at hsep2; cases hsep2
        simp only [↓reduceDIte, act, hguard, ↓reduceIte, List.all_eq_true,
          List.mem_finRange, true_implies]
        intro r
        split
        · next hne =>
          split
          · next har => exact ih r hne har
          · rfl
        · rfl
      · simp_all

/-- The canonical least Boolean valuation for `o`, assigning `B(v, p)` to
`branchBool o (v, p)` and `Accept` to `solve o`. -/
def leastValuation (o : Oracles vertices ports) : Atom vertices ports → Bool
  | .branch v p => branchBool o (v, p)
  | .accept => solve o

theorem leastValuation_eq_true_iff (o : Oracles vertices ports)
    (a : Atom vertices ports) :
    leastValuation o a = true ↔ leastInterpretation o a := by
  cases a with
  | branch v p => exact branchBool_eq_true_iff o (v, p)
  | accept => exact solve_iff o

theorem leastValuation_isModel (o : Oracles vertices ports) :
    IsModel o (valuationToInterpretation (leastValuation o)) where
  branchRule := by
    intro v u p q helig hprem
    exact (leastValuation_eq_true_iff o (.branch v p)).mpr
      ((leastInterpretation_isModel o).branchRule helig fun r hne har =>
        (leastValuation_eq_true_iff o (.branch u r)).mp (hprem r hne har))
  rootRule := by
    intro v hroot hprem
    exact (leastValuation_eq_true_iff o .accept).mpr
      ((leastInterpretation_isModel o).rootRule hroot fun p hp =>
        (leastValuation_eq_true_iff o (.branch v p)).mp (hprem p hp))

theorem eval_toCNF_leastValuation (o : Oracles vertices ports) :
    (toCNF o).eval (leastValuation o) = true :=
  (eval_toCNF_eq_true_iff_isModel o (leastValuation o)).mpr (leastValuation_isModel o)

theorem leastValuation_le_of_eval_toCNF {o : Oracles vertices ports}
    {σ : Atom vertices ports → Bool} (hσ : (toCNF o).eval σ = true)
    (a : Atom vertices ports) (ha : leastValuation o a = true) :
    σ a = true :=
  leastInterpretation_le ((eval_toCNF_eq_true_iff_isModel o σ).mp hσ) a
    ((leastValuation_eq_true_iff o a).mp ha)

/-- `refutationCNF o` (`T(o) ∪ {¬Accept}`) is satisfiable if and only if
`HiddenTree.solve o = false`. -/
theorem refutationCNF_satisfiable_iff_solve_eq_false (o : Oracles vertices ports) :
    (refutationCNF o).Satisfiable ↔ solve o = false := by
  constructor
  · rintro ⟨σ, hσ⟩
    obtain ⟨hM, hacc⟩ := (eval_refutationCNF_eq_true_iff o σ).mp hσ
    cases hsolve : solve o with
    | false => rfl
    | true =>
      have hent : Entails o .accept := (solve_iff_entails_accept o).mp hsolve
      have htrue : σ .accept = true := hent (valuationToInterpretation σ) hM
      rw [hacc] at htrue
      contradiction
  · intro hfalse
    refine ⟨leastValuation o, (eval_refutationCNF_eq_true_iff o (leastValuation o)).mpr ?_⟩
    exact ⟨leastValuation_isModel o, hfalse⟩

/-- `HiddenTree.solve o = true` if and only if `refutationCNF o` (`T(o) ∪ {¬Accept}`)
is unsatisfiable. -/
theorem solve_iff_not_satisfiable_refutationCNF (o : Oracles vertices ports) :
    solve o = true ↔ ¬ (refutationCNF o).Satisfiable := by
  rw [refutationCNF_satisfiable_iff_solve_eq_false]
  cases solve o <;> simp

/-- Unsatisfiability of `refutationCNF o` is equivalent to `HiddenTree.solve o = true`. -/
theorem not_satisfiable_refutationCNF_iff_solve (o : Oracles vertices ports) :
    ¬ (refutationCNF o).Satisfiable ↔ solve o = true :=
  (solve_iff_not_satisfiable_refutationCNF o).symm

/-! ### Functorial variable mapping for combining openings -/

/-- Compile `o` to a finite definite Horn CNF over variable type `V` via `f`. -/
def toCNFMap {V : Type*} (f : Atom vertices ports → V) (o : Oracles vertices ports) : CNF V :=
  (toCNF o).relabel f

/-- Compile `T(o) ∪ {¬Accept}` to a finite Horn CNF over variable type `V` via `f`. -/
def refutationCNFMap {V : Type*} (f : Atom vertices ports → V) (o : Oracles vertices ports) :
    CNF V :=
  (refutationCNF o).relabel f

@[simp] theorem toCNFMap_id (o : Oracles vertices ports) :
    toCNFMap id o = toCNF o :=
  CNF.relabel_id _

@[simp] theorem refutationCNFMap_id (o : Oracles vertices ports) :
    refutationCNFMap id o = refutationCNF o :=
  CNF.relabel_id _

@[simp] theorem relabel_toCNFMap {V W : Type*} (g : V → W)
    (f : Atom vertices ports → V) (o : Oracles vertices ports) :
    (toCNFMap f o).relabel g = toCNFMap (g ∘ f) o :=
  cnf_relabel_comp g f _

@[simp] theorem relabel_refutationCNFMap {V W : Type*} (g : V → W)
    (f : Atom vertices ports → V) (o : Oracles vertices ports) :
    (refutationCNFMap f o).relabel g = refutationCNFMap (g ∘ f) o :=
  cnf_relabel_comp g f _

theorem toCNFMap_isHorn {V : Type*} (f : Atom vertices ports → V)
    (o : Oracles vertices ports) :
    (toCNFMap f o).IsHorn :=
  (cnf_isHorn_relabel f _).mpr (toCNF_isHorn o)

theorem refutationCNFMap_isHorn {V : Type*} (f : Atom vertices ports → V)
    (o : Oracles vertices ports) :
    (refutationCNFMap f o).IsHorn :=
  (cnf_isHorn_relabel f _).mpr (refutationCNF_isHorn o)

theorem eval_toCNFMap_eq_true_iff {V : Type*} (f : Atom vertices ports → V)
    (o : Oracles vertices ports) (σ : V → Bool) :
    (toCNFMap f o).eval σ = true ↔ IsModel o (valuationToInterpretation (σ ∘ f)) := by
  rw [toCNFMap, CNF.eval_relabel, eval_toCNF_eq_true_iff_isModel]

theorem eval_refutationCNFMap_eq_true_iff {V : Type*} (f : Atom vertices ports → V)
    (o : Oracles vertices ports) (σ : V → Bool) :
    (refutationCNFMap f o).eval σ = true ↔
      IsModel o (valuationToInterpretation (σ ∘ f)) ∧ σ (f .accept) = false := by
  rw [refutationCNFMap, CNF.eval_relabel, eval_refutationCNF_eq_true_iff]
  rfl

theorem refutationCNFMap_satisfiable_iff_solve_eq_false {V : Type*}
    {f : Atom vertices ports → V} (hf : Function.Injective f)
    (o : Oracles vertices ports) :
    (refutationCNFMap f o).Satisfiable ↔ solve o = false := by
  rw [refutationCNFMap, CNF.satisfiable_relabel hf,
    refutationCNF_satisfiable_iff_solve_eq_false]

theorem solve_iff_not_satisfiable_refutationCNFMap {V : Type*}
    {f : Atom vertices ports → V} (hf : Function.Injective f)
    (o : Oracles vertices ports) :
    solve o = true ↔ ¬ (refutationCNFMap f o).Satisfiable := by
  rw [refutationCNFMap, CNF.satisfiable_relabel hf,
    solve_iff_not_satisfiable_refutationCNF]

/-! ### Finite size bounds -/

private theorem length_flatMap_le_mul {α β : Type*} (xs : List α) (f : α → List β) (k : Nat)
    (hk : ∀ x ∈ xs, (f x).length ≤ k) :
    (xs.flatMap f).length ≤ xs.length * k := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
    have hx := hk x List.mem_cons_self
    have hxs := ih fun y hy => hk y (List.mem_cons_of_mem _ hy)
    omega

theorem branchClause_length_le (o : Oracles vertices ports)
    (v u : Fin vertices) (p q : Fin ports) :
    (branchClause o v u p q).length ≤ ports + 1 := by
  have hlen : (branchPremises o u q).length ≤ ports := by
    simpa [branchPremises, List.length_finRange] using
      List.length_filter_le (fun r : Fin ports => (r != q) && o.active u r) (List.finRange ports)
  simp only [branchClause, Clause.imp, Clause.impLits, List.length_append, List.length_map,
    List.length_singleton]
  omega

theorem rootClause_length_le (o : Oracles vertices ports) (v : Fin vertices) :
    (rootClause o v).length ≤ ports + 1 := by
  have hlen : (rootPremises o v).length ≤ ports := by
    simpa [rootPremises, List.length_finRange] using
      List.length_filter_le (fun p : Fin ports => o.active v p) (List.finRange ports)
  simp only [rootClause, Clause.imp, Clause.impLits, List.length_append, List.length_map,
    List.length_singleton]
  omega

theorem branchClauses_length_le (o : Oracles vertices ports) :
    (branchClauses o).length ≤ vertices * vertices := by
  have hinner : ∀ v : Fin vertices,
      ((List.finRange vertices).flatMap fun u =>
        match o.separate v u, o.separate u v with
        | some p, some q =>
          if o.active u q && edgeGuard o v u q then [branchClause o v u p q] else []
        | _, _ => []).length ≤ vertices := by
    intro v
    have hbound := length_flatMap_le_mul (List.finRange vertices) (fun u =>
        match o.separate v u, o.separate u v with
        | some p, some q =>
          if o.active u q && edgeGuard o v u q then [branchClause o v u p q] else []
        | _, _ => []) 1 (by
      intro u _
      cases o.separate v u <;> cases o.separate u v
      · simp
      · simp
      · simp
      · dsimp only
        split <;> simp)
    simpa [List.length_finRange] using hbound
  have houter := length_flatMap_le_mul (List.finRange vertices) (fun v =>
      (List.finRange vertices).flatMap fun u =>
        match o.separate v u, o.separate u v with
        | some p, some q =>
          if o.active u q && edgeGuard o v u q then [branchClause o v u p q] else []
        | _, _ => []) vertices (fun v _ => hinner v)
  simpa [branchClauses, List.length_finRange] using houter

theorem rootClauses_length_le (o : Oracles vertices ports) :
    (rootClauses o).length ≤ vertices := by
  simpa [rootClauses, List.length_finRange] using
    List.length_filter_le (fun v : Fin vertices => o.rootOK v) (List.finRange vertices)

theorem toCNF_length_le (o : Oracles vertices ports) :
    (toCNF o).length ≤ vertices * vertices + vertices := by
  rw [toCNF, List.length_append]
  exact Nat.add_le_add (branchClauses_length_le o) (rootClauses_length_le o)

theorem refutationCNF_length_le (o : Oracles vertices ports) :
    (refutationCNF o).length ≤ vertices * vertices + vertices + 1 := by
  rw [refutationCNF, List.length_cons]
  exact Nat.add_le_add_right (toCNF_length_le o) 1

theorem clause_length_le_of_mem_toCNF (o : Oracles vertices ports)
    {c : Clause (Atom vertices ports)} (hc : c ∈ toCNF o) :
    c.length ≤ ports + 1 := by
  rcases List.mem_append.mp hc with hbranch | hroot
  · obtain ⟨v, u, p, q, _, rfl⟩ := (mem_branchClauses_iff o c).mp hbranch
    exact branchClause_length_le o v u p q
  · obtain ⟨v, _, rfl⟩ := (mem_rootClauses_iff o c).mp hroot
    exact rootClause_length_le o v

theorem clause_length_le_of_mem_refutationCNF (o : Oracles vertices ports)
    {c : Clause (Atom vertices ports)} (hc : c ∈ refutationCNF o) :
    c.length ≤ ports + 1 := by
  rcases List.mem_cons.mp hc with rfl | hmem
  · simp [negAcceptClause]
  · exact clause_length_le_of_mem_toCNF o hmem

end MapFolding.HiddenTree.Horn
