import MapFolding.HiddenTree

/-! Horn-logic characterization of `MapFolding.HiddenTree.solve`.

For arbitrary hidden-tree `Oracles`, the dynamic-programming recurrence corresponds
to a propositional definite Horn theory over atoms `B(v, p)` (port `p` of candidate
`v` can be closed by a valid branch) and `Accept` (some valid root has all of its
active ports closed):

* **Branch rule schema.** For every eligible neighbor `(u, q)` of `(v, p)` — where
  `separate v u = some p`, `separate u v = some q`, `active u q = true`, and the
  edge guard selects `leafEdge v u` when `u` has no other active port and
  `openEdge v u` otherwise — we include the Horn clause
  `(⋀_{r ≠ q, active u r} B(u, r)) → B(v, p)`.
  When `u` has no other active port, the premise is empty (a unit fact).
* **Root rule schema.** For every candidate `v` with `rootOK v = true`, we include
  the Horn clause `(⋀_{active v p} B(v, p)) → Accept`.

Models are defined directly by local closure under these two rule schemas, without
referencing `Branch` or `HasSolution`. We show that `(Branch, HasSolution)` forms
the least model, yielding `Branch o (v, p) ↔ Entails o (.branch v p)` and the main
theorem `solve_iff_entails_accept : solve o = true ↔ Entails o .accept`. -/

namespace MapFolding.HiddenTree.Horn

variable {vertices ports : Nat}

/-- Propositional atoms of the hidden-tree Horn theory: `branch v p` represents
`B(v, p)` and `accept` represents `Accept`. -/
inductive Atom (vertices ports : Nat) where
  | branch (v : Fin vertices) (p : Fin ports)
  | accept
  deriving DecidableEq, Repr

/-- A propositional interpretation assigning a truth value to each Horn atom. -/
abbrev Interpretation (vertices ports : Nat) := Atom vertices ports → Prop

/-- Whether candidate `u` has at least one active port distinct from `q`. -/
def hasOtherActive (o : Oracles vertices ports) (u : Fin vertices) (q : Fin ports) : Bool :=
  (List.finRange ports).any fun r => (r != q) && o.active u r

theorem hasOtherActive_eq_true_iff (o : Oracles vertices ports)
    (u : Fin vertices) (q : Fin ports) :
    hasOtherActive o u q = true ↔ ∃ r, r ≠ q ∧ o.active u r = true := by
  simp [hasOtherActive, Bool.and_eq_true]

theorem hasOtherActive_eq_false_iff (o : Oracles vertices ports)
    (u : Fin vertices) (q : Fin ports) :
    hasOtherActive o u q = false ↔ ∀ r, r ≠ q → o.active u r = false := by
  constructor
  · intro h r ne
    cases hr : o.active u r with
    | false => rfl
    | true =>
      have ht : hasOtherActive o u q = true :=
        (hasOtherActive_eq_true_iff o u q).mpr ⟨r, ne, hr⟩
      rw [h] at ht
      contradiction
  · intro h
    cases ht : hasOtherActive o u q with
    | false => rfl
    | true =>
      obtain ⟨r, ne, hr⟩ := (hasOtherActive_eq_true_iff o u q).mp ht
      rw [h r ne] at hr
      contradiction

/-- Edge guard for the branch Horn clause from `(u, q)` into `(v, p)`: selects
`leafEdge v u` when `u` has no other active port, and `openEdge v u` otherwise. -/
def edgeGuard (o : Oracles vertices ports) (v u : Fin vertices) (q : Fin ports) : Bool :=
  if hasOtherActive o u q then o.openEdge v u else o.leafEdge v u

/-- Neighbor `(u, q)` is eligible to close port `p` of `v` when `v` and `u`
separate into each other across `(p, q)`, port `q` of `u` is active, and
`edgeGuard` accepts `(v, u)`. -/
def EligibleNeighbor (o : Oracles vertices ports) (v u : Fin vertices)
    (p q : Fin ports) : Prop :=
  o.separate v u = some p ∧
  o.separate u v = some q ∧
  o.active u q = true ∧
  edgeGuard o v u q = true

/-- An interpretation `I` is a model of the Horn theory for `o` when it satisfies
every local branch clause and every local root clause directly. -/
structure IsModel (o : Oracles vertices ports) (I : Interpretation vertices ports) : Prop where
  /-- Branch rule schema: for every eligible neighbor `(u, q)` of `(v, p)`,
  `⋀_{r ≠ q, active u r} B(u, r) → B(v, p)`. -/
  branchRule :
    ∀ {v u : Fin vertices} {p q : Fin ports},
      EligibleNeighbor o v u p q →
      (∀ r, r ≠ q → o.active u r = true → I (.branch u r)) →
      I (.branch v p)
  /-- Root rule schema: for every valid root `v`,
  `⋀_{active v p} B(v, p) → Accept`. -/
  rootRule :
    ∀ {v : Fin vertices},
      o.rootOK v = true →
      (∀ p, o.active v p = true → I (.branch v p)) →
      I .accept

/-- Semantic Horn entailment: `a` holds in every model of the Horn theory for `o`. -/
def Entails (o : Oracles vertices ports) (a : Atom vertices ports) : Prop :=
  ∀ I : Interpretation vertices ports, IsModel o I → I a

/-- The canonical least interpretation for `o`, mapping `B(v, p)` to `Branch o (v, p)`
and `Accept` to `HasSolution o`. -/
def leastInterpretation (o : Oracles vertices ports) : Interpretation vertices ports
  | .branch v p => Branch o (v, p)
  | .accept => HasSolution o

/-- `leastInterpretation o` satisfies every local Horn clause of `o`. -/
theorem leastInterpretation_isModel (o : Oracles vertices ports) :
    IsModel o (leastInterpretation o) where
  branchRule := by
    intro v u p q ⟨out, back, act, guard⟩ hprem
    cases hother : hasOtherActive o u q with
    | false =>
      have closed : ∀ r, r ≠ q → o.active u r = false :=
        (hasOtherActive_eq_false_iff o u q).mp hother
      have leafE : o.leafEdge v u = true := by
        simpa [edgeGuard, hother] using guard
      exact Branch.leaf out back act closed leafE
    | true =>
      have nonempty : ∃ r, r ≠ q ∧ o.active u r = true :=
        (hasOtherActive_eq_true_iff o u q).mp hother
      have openE : o.openEdge v u = true := by
        simpa [edgeGuard, hother] using guard
      exact Branch.join out back act openE nonempty hprem
  rootRule := by
    intro v hroot hprem
    exact ⟨v, hroot, hprem⟩

/-- By structural induction on `Branch`, every model of the Horn theory for `o`
satisfies `B(v, p)` whenever `Branch o (v, p)` holds. -/
theorem branch_imp_model {o : Oracles vertices ports} {I : Interpretation vertices ports}
    (hI : IsModel o I) {s : State vertices ports} (h : Branch o s) :
    I (.branch s.1 s.2) := by
  induction h with
  | leaf out back act closed leafE =>
    have hother := (hasOtherActive_eq_false_iff o _ _).mpr closed
    refine hI.branchRule ⟨out, back, act, by simp [edgeGuard, hother, leafE]⟩ ?_
    intro r ne hr
    rw [closed r ne] at hr
    contradiction
  | join out back act openE nonempty _ ih =>
    have hother := (hasOtherActive_eq_true_iff o _ _).mpr nonempty
    exact hI.branchRule ⟨out, back, act, by simp [edgeGuard, hother, openE]⟩ ih

/-- Every model of the Horn theory for `o` satisfies `Accept` whenever
`HasSolution o` holds. -/
theorem hasSolution_imp_model {o : Oracles vertices ports} {I : Interpretation vertices ports}
    (hI : IsModel o I) (h : HasSolution o) :
    I .accept := by
  obtain ⟨v, hroot, hbranches⟩ := h
  exact hI.rootRule hroot fun p hp => branch_imp_model hI (hbranches p hp)

/-- `leastInterpretation o` is the least model: every atom true in it holds in
every model `I` of the Horn theory for `o`. -/
theorem leastInterpretation_le {o : Oracles vertices ports} {I : Interpretation vertices ports}
    (hI : IsModel o I) (a : Atom vertices ports) :
    leastInterpretation o a → I a := by
  cases a with
  | branch v p => exact branch_imp_model hI
  | accept => exact hasSolution_imp_model hI

/-- An atom is entailed by the Horn theory for `o` if and only if it holds in
the least model `leastInterpretation o`. -/
theorem entails_iff_leastInterpretation (o : Oracles vertices ports)
    (a : Atom vertices ports) :
    Entails o a ↔ leastInterpretation o a :=
  ⟨fun h => h (leastInterpretation o) (leastInterpretation_isModel o),
   fun ha _ hI => leastInterpretation_le hI a ha⟩

/-- `Branch o (v, p)` holds if and only if the Horn theory for `o` entails `B(v, p)`. -/
theorem branch_iff_entails (o : Oracles vertices ports) (v : Fin vertices) (p : Fin ports) :
    Branch o (v, p) ↔ Entails o (.branch v p) :=
  (entails_iff_leastInterpretation o (.branch v p)).symm

/-- `HasSolution o` holds if and only if the Horn theory for `o` entails `Accept`. -/
theorem hasSolution_iff_entails_accept (o : Oracles vertices ports) :
    HasSolution o ↔ Entails o .accept :=
  (entails_iff_leastInterpretation o .accept).symm

/-- The verified dynamic-programming solver `HiddenTree.solve` accepts `o` if
and only if the Horn theory for `o` entails `Accept`. -/
theorem solve_iff_entails_accept (o : Oracles vertices ports) :
    solve o = true ↔ Entails o .accept :=
  (solve_iff o).trans (hasSolution_iff_entails_accept o)

/-- `Accept` fails to be entailed if and only if the Horn theory for `o` admits
a model in which `Accept` is false. -/
theorem not_entails_accept_iff_exists_countermodel (o : Oracles vertices ports) :
    ¬ Entails o .accept ↔ ∃ I : Interpretation vertices ports, IsModel o I ∧ ¬ I .accept := by
  constructor
  · intro h
    refine ⟨leastInterpretation o, leastInterpretation_isModel o, ?_⟩
    intro hacc
    exact h ((hasSolution_iff_entails_accept o).mp hacc)
  · rintro ⟨I, hI, hnot⟩ hent
    exact hnot (hent I hI)

/-- `HiddenTree.solve` returns `false` if and only if the Horn theory for `o`
admits a model falsifying `Accept`. -/
theorem solve_eq_false_iff_exists_countermodel (o : Oracles vertices ports) :
    solve o = false ↔ ∃ I : Interpretation vertices ports, IsModel o I ∧ ¬ I .accept := by
  rw [← not_entails_accept_iff_exists_countermodel, ← solve_iff_entails_accept]
  cases solve o <;> simp

/-- `HiddenTree.solve` returns `true` if and only if no model of the Horn theory
for `o` falsifies `Accept` (equivalently, `T ∪ {¬Accept}` is unsatisfiable). -/
theorem solve_iff_no_countermodel (o : Oracles vertices ports) :
    solve o = true ↔ ¬ ∃ I : Interpretation vertices ports, IsModel o I ∧ ¬ I .accept := by
  rw [← solve_eq_false_iff_exists_countermodel]
  cases solve o <;> simp

end MapFolding.HiddenTree.Horn
