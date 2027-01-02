import MapFolding.HornCNF
import CslibFrontier.Logics.Propositional.CNF.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat

/-!
# Generic polynomial-time Horn CNF rule generator for 3-port hidden-tree oracles

Given an arbitrary encoded input type `(X, encX)` and a `RawOracle X` providing polynomial-time
local tests with unary-encoded natural indices:
* `n : X → Nat` (vertex count, unary),
* `active : X → Nat → Nat → Bool` (active port test),
* `separate : X → Nat → Nat → Nat` (separation port, returning `0, 1, 2` or `3` for `none`),
* `rootOK : X → Nat → Bool` (valid root test),
* `edgeGuard : X → Nat → Nat → Nat → Bool` (edge compatibility guard),

this module constructs an explicit polynomial-time compiler
`rawRefutationCNF r : X → CNF Nat` into `encCNFOver encUnary`
(definitionally `encList (encList (encProd encUnary encBool))`), using `List.range (r.n x)` for
vertex loops and the constant port list `[0, 1, 2]`.

Whenever `r` agrees with a 3-port `HiddenTree.Oracles m 3` at input `x` on all in-bounds indices
(`r.Agrees x o`), we prove exact equality:
`rawRefutationCNF r x = HiddenTree.Horn.refutationCNFMap number o`,
where `number` maps `.accept ↦ 0` and `.branch v p ↦ 1 + 3 * v.val + p.val`.
-/

namespace MapFolding.Rules

open Cslib.Logic.PL Turing.MultiTapeTM ComputableInPolyTime
open MapFolding.HiddenTree.Horn

/-! ### 1. Atom numbering and 3-port encoding -/

/-- Canonical injective numbering of `HiddenTree.Horn.Atom n 3` into `Nat`:
`0` for `.accept` and `1 + 3 * v.val + p.val` for `.branch v p`. -/
def number {n : Nat} : Atom n 3 → Nat
  | .accept => 0
  | .branch v p => 1 + 3 * v.val + p.val

/-- Raw variable index for a branch atom `B(v, p)` with natural vertex and port indices. -/
def branchVar (v p : Nat) : Nat :=
  1 + 3 * v + p

@[simp] theorem number_accept {n : Nat} : number (n := n) .accept = 0 := rfl

@[simp] theorem number_branch {n : Nat} (v : Fin n) (p : Fin 3) :
    number (.branch v p) = branchVar v.val p.val := rfl

theorem number_injective {n : Nat} : Function.Injective (number (n := n)) := by
  intro a b
  cases a <;> cases b <;> simp only [number, Atom.branch.injEq, Fin.ext_iff]
  all_goals first | exact id | omega

/-- Fixed constant list of the three port indices `0, 1, 2`. -/
def ports3 : List Nat := [0, 1, 2]

/-- Encode `Option (Fin 3)` as a natural number: `0, 1, 2` for `some p` and `3` for `none`. -/
def encodePort : Option (Fin 3) → Nat
  | some p => p.val
  | none => 3

@[simp] theorem encodePort_some (p : Fin 3) : encodePort (some p) = p.val := rfl

@[simp] theorem encodePort_none : encodePort none = 3 := rfl

/-! ### 2. Raw local oracle interface -/

/-- Raw local tests for a 3-port hidden-tree instance over an arbitrary input type `X`.
Natural vertex and port indices are passed directly; `separate x v u` returns `0, 1, 2`
for `some p` and `3` for `none`. -/
structure RawOracle (X : Type) where
  n : X → Nat
  active : X → Nat → Nat → Bool
  separate : X → Nat → Nat → Nat
  rootOK : X → Nat → Bool
  edgeGuard : X → Nat → Nat → Nat → Bool

/-- Polynomial-time computability of the five raw local tests of a `RawOracle`, with all
natural-number counts and indices encoded in unary (`encUnary`). -/
structure RawOracle.PolyTime {X : Type} (encX : X ↪ List Bool) (r : RawOracle X) : Prop where
  n : ComputableInPolyTime r.n encX encUnary
  active : ComputableInPolyTime (fun t : X × Nat × Nat => r.active t.1 t.2.1 t.2.2)
    (encProd encX (encProd encUnary encUnary)) encBool
  separate : ComputableInPolyTime (fun t : X × Nat × Nat => r.separate t.1 t.2.1 t.2.2)
    (encProd encX (encProd encUnary encUnary)) encUnary
  rootOK : ComputableInPolyTime (fun t : X × Nat => r.rootOK t.1 t.2)
    (encProd encX encUnary) encBool
  edgeGuard : ComputableInPolyTime
    (fun t : X × Nat × Nat × Nat => r.edgeGuard t.1 t.2.1 t.2.2.1 t.2.2.2)
    (encProd encX (encProd encUnary (encProd encUnary encUnary))) encBool

/-- Pointwise agreement between a `RawOracle` at input `x` and a 3-port `HiddenTree.Oracles m 3`
on all in-bounds vertex indices `v, u : Fin m` and port indices `p, q : Fin 3`. -/
structure RawOracle.Agrees {X : Type} (r : RawOracle X) (x : X) {m : Nat}
    (o : HiddenTree.Oracles m 3) : Prop where
  n_eq : r.n x = m
  active_eq : ∀ (v : Fin m) (p : Fin 3), r.active x v.val p.val = o.active v p
  separate_eq : ∀ (v u : Fin m), r.separate x v.val u.val = encodePort (o.separate v u)
  rootOK_eq : ∀ (v : Fin m), r.rootOK x v.val = o.rootOK v
  edgeGuard_eq : ∀ (v u : Fin m) (q : Fin 3),
    r.edgeGuard x v.val u.val q.val = HiddenTree.Horn.edgeGuard o v u q

/-! ### 3. Optional helper for deriving `edgeGuard` from `leafEdge` and `openEdge` -/

/-- Test whether vertex `u` has an active port distinct from `q` among `[0, 1, 2]`. -/
def rawHasOtherActive {X : Type} (active : X → Nat → Nat → Bool) (x : X) (u q : Nat) : Bool :=
  ports3.any fun k => (k != q) && active x u k

/-- Build the raw edge guard from raw `active`, `leafEdge`, and `openEdge` tests,
matching `HiddenTree.Horn.edgeGuard`. -/
def rawEdgeGuardOfEdges {X : Type} (active : X → Nat → Nat → Bool)
    (leafEdge openEdge : X → Nat → Nat → Bool) (x : X) (v u q : Nat) : Bool :=
  if rawHasOtherActive active x u q then openEdge x v u else leafEdge x v u

/-! ### 4. Raw Horn CNF generator using `List.range` and `ports3` -/

/-- Active branch premises `B(u, k)` for ports `k ∈ [0, 1, 2]` with `k ≠ q`. -/
def rawBranchPremises {X : Type} (r : RawOracle X) (x : X) (u q : Nat) : List Nat :=
  (ports3.filter fun k => (k != q) && r.active x u k).map (branchVar u)

/-- Definite Horn branch clause `(⋀_{k ≠ q, active u k} B(u, k)) → B(v, p)`. -/
def rawBranchClause {X : Type} (r : RawOracle X) (x : X) (v u p q : Nat) : Clause Nat :=
  Clause.imp (rawBranchPremises r x u q) (branchVar v p)

/-- Emit the branch clause for candidate pair `(v, u)` if both separations are `< 3`
and the active and edge-guard checks hold. -/
def rawBranchPair {X : Type} (r : RawOracle X) (x : X) (v u : Nat) : CNF Nat :=
  let p := r.separate x v u
  let q := r.separate x u v
  if decide (p < 3) && decide (q < 3) && r.active x u q && r.edgeGuard x v u q then
    [rawBranchClause r x v u p q]
  else
    []

/-- All branch clauses over `List.range (r.n x) × List.range (r.n x)`. -/
def rawBranchClauses {X : Type} (r : RawOracle X) (x : X) : CNF Nat :=
  (List.range (r.n x)).flatMap fun v =>
    (List.range (r.n x)).flatMap fun u =>
      rawBranchPair r x v u

/-- Active branch premises `B(v, p)` for ports `p ∈ [0, 1, 2]`. -/
def rawRootPremises {X : Type} (r : RawOracle X) (x : X) (v : Nat) : List Nat :=
  (ports3.filter fun p => r.active x v p).map (branchVar v)

/-- Definite Horn root clause `(⋀_{active v p} B(v, p)) → Accept`. -/
def rawRootClause {X : Type} (r : RawOracle X) (x : X) (v : Nat) : Clause Nat :=
  Clause.imp (rawRootPremises r x v) 0

/-- All root clauses over `List.range (r.n x)` filtered by `r.rootOK x`. -/
def rawRootClauses {X : Type} (r : RawOracle X) (x : X) : CNF Nat :=
  ((List.range (r.n x)).filter fun v => r.rootOK x v).map (rawRootClause r x)

/-- Raw definite Horn theory `branchClauses ++ rootClauses`. -/
def rawToCNF {X : Type} (r : RawOracle X) (x : X) : CNF Nat :=
  rawBranchClauses r x ++ rawRootClauses r x

/-- Raw Horn refutation formula `[(0, false)] :: (branchClauses ++ rootClauses)`. -/
def rawRefutationCNF {X : Type} (r : RawOracle X) (x : X) : CNF Nat :=
  [(0, false)] :: rawToCNF r x

/-! ### 5. Horn syntax preservation -/

theorem rawBranchClauses_isHorn {X : Type} (r : RawOracle X) (x : X) :
    (rawBranchClauses r x).IsHorn := by
  rw [rawBranchClauses, cnf_isHorn_flatMap]
  intro v _
  rw [cnf_isHorn_flatMap]
  intro u _
  unfold rawBranchPair
  dsimp only
  split
  · rw [cnf_isHorn_cons]
    exact ⟨clause_isHorn_imp _ _, cnf_isHorn_nil⟩
  · exact cnf_isHorn_nil

theorem rawRootClauses_isHorn {X : Type} (r : RawOracle X) (x : X) :
    (rawRootClauses r x).IsHorn := by
  intro c hc
  obtain ⟨v, _, rfl⟩ := List.mem_map.mp hc
  exact clause_isHorn_imp _ _

theorem rawToCNF_isHorn {X : Type} (r : RawOracle X) (x : X) :
    (rawToCNF r x).IsHorn :=
  cnf_isHorn_append.mpr ⟨rawBranchClauses_isHorn r x, rawRootClauses_isHorn r x⟩

theorem rawRefutationCNF_isHorn {X : Type} (r : RawOracle X) (x : X) :
    (rawRefutationCNF r x).IsHorn :=
  cnf_isHorn_cons.mpr ⟨clause_isHorn_negUnit 0, rawToCNF_isHorn r x⟩

/-! ### 6. Exact equality with `toCNFMap number o` and `refutationCNFMap number o` -/

private theorem map_val_finRange (k : Nat) :
    (List.finRange k).map Fin.val = List.range k := by
  apply List.ext_getElem (by simp)
  intro i hi _
  simp

private theorem map_val_finRange_three :
    (List.finRange 3).map Fin.val = ports3 := by
  decide

private theorem fin_val_bne_eq {k : Nat} (a b : Fin k) :
    (a.val != b.val) = (a != b) := by
  cases a; cases b; simp [_root_.bne]

private theorem clause_relabel_imp {V W : Type*} (f : V → W) (hyps : List V) (concl : V) :
    (Clause.imp hyps concl).relabel f = Clause.imp (hyps.map f) (f concl) := by
  simp [Clause.imp, Clause.impLits, Clause.relabel, List.map_append, List.map_map,
    Function.comp_def, Std.Internal.Sat.Literal.negate]

theorem rawHasOtherActive_eq {X : Type} {active : X → Nat → Nat → Bool} {x : X}
    {m : Nat} {o : HiddenTree.Oracles m 3} (u : Fin m) (q : Fin 3)
    (hact : ∀ p : Fin 3, active x u.val p.val = o.active u p) :
    rawHasOtherActive active x u.val q.val = HiddenTree.Horn.hasOtherActive o u q := by
  unfold rawHasOtherActive HiddenTree.Horn.hasOtherActive
  rw [← map_val_finRange_three, List.any_map]
  have hfn : (fun r : Fin 3 => (r.val != q.val) && active x u.val r.val) =
      (fun r : Fin 3 => (r != q) && o.active u r) := by
    funext r
    rw [fin_val_bne_eq, hact r]
  exact congrArg (List.finRange 3).any hfn

theorem rawEdgeGuardOfEdges_eq {X : Type} {active : X → Nat → Nat → Bool}
    {leafEdge openEdge : X → Nat → Nat → Bool} {x : X}
    {m : Nat} {o : HiddenTree.Oracles m 3} (v u : Fin m) (q : Fin 3)
    (hact : ∀ p : Fin 3, active x u.val p.val = o.active u p)
    (hleaf : leafEdge x v.val u.val = o.leafEdge v u)
    (hopen : openEdge x v.val u.val = o.openEdge v u) :
    rawEdgeGuardOfEdges active leafEdge openEdge x v.val u.val q.val =
      HiddenTree.Horn.edgeGuard o v u q := by
  unfold rawEdgeGuardOfEdges HiddenTree.Horn.edgeGuard
  rw [rawHasOtherActive_eq u q hact, hleaf, hopen]

theorem rawBranchPremises_eq {X : Type} {r : RawOracle X} {x : X}
    {m : Nat} {o : HiddenTree.Oracles m 3} (u : Fin m) (q : Fin 3)
    (hact : ∀ p : Fin 3, r.active x u.val p.val = o.active u p) :
    rawBranchPremises r x u.val q.val = (branchPremises o u q).map number := by
  unfold rawBranchPremises branchPremises
  rw [← map_val_finRange_three, List.filter_map, List.map_map, List.map_map]
  have hfilt :
      (List.finRange 3).filter (fun k : Fin 3 => (k.val != q.val) && r.active x u.val k.val) =
      (List.finRange 3).filter (fun k : Fin 3 => (k != q) && o.active u k) := by
    apply List.filter_congr
    intro k _
    rw [fin_val_bne_eq, hact k]
  change ((List.finRange 3).filter (fun k : Fin 3 => (k.val != q.val) && r.active x u.val k.val)).map
      (fun k : Fin 3 => branchVar u.val k.val) = _
  rw [hfilt]
  rfl

theorem rawBranchClause_eq {X : Type} {r : RawOracle X} {x : X}
    {m : Nat} {o : HiddenTree.Oracles m 3} (v u : Fin m) (p q : Fin 3)
    (hact : ∀ k : Fin 3, r.active x u.val k.val = o.active u k) :
    rawBranchClause r x v.val u.val p.val q.val =
      (branchClause o v u p q).relabel number := by
  unfold rawBranchClause branchClause
  rw [clause_relabel_imp, rawBranchPremises_eq u q hact]
  rfl

theorem rawBranchClauses_eq {X : Type} {r : RawOracle X} {x : X}
    {m : Nat} {o : HiddenTree.Oracles m 3} (h : r.Agrees x o) :
    rawBranchClauses r x = (branchClauses o).relabel number := by
  unfold rawBranchClauses branchClauses CNF.relabel
  rw [h.n_eq, ← map_val_finRange m, List.flatMap_map, List.map_flatMap]
  congr 1
  funext v
  rw [List.flatMap_map, List.map_flatMap]
  congr 1
  funext u
  unfold rawBranchPair
  rw [h.separate_eq v u, h.separate_eq u v]
  cases hvu : o.separate v u with
  | none => simp [encodePort]
  | some p =>
    cases huv : o.separate u v with
    | none => simp [encodePort]
    | some q =>
      simp only [encodePort, p.isLt, q.isLt, decide_true, Bool.true_and,
        h.active_eq u q, h.edgeGuard_eq v u q]
      split
      · simp only [List.map_singleton]
        congr 1
        exact rawBranchClause_eq v u p q (h.active_eq u)
      · rfl

theorem rawRootPremises_eq {X : Type} {r : RawOracle X} {x : X}
    {m : Nat} {o : HiddenTree.Oracles m 3} (v : Fin m)
    (hact : ∀ p : Fin 3, r.active x v.val p.val = o.active v p) :
    rawRootPremises r x v.val = (rootPremises o v).map number := by
  unfold rawRootPremises rootPremises
  rw [← map_val_finRange_three, List.filter_map, List.map_map, List.map_map]
  have hfilt :
      (List.finRange 3).filter (fun p : Fin 3 => r.active x v.val p.val) =
      (List.finRange 3).filter (fun p : Fin 3 => o.active v p) := by
    apply List.filter_congr
    intro p _
    exact hact p
  change ((List.finRange 3).filter (fun p : Fin 3 => r.active x v.val p.val)).map
      (fun p : Fin 3 => branchVar v.val p.val) = _
  rw [hfilt]
  rfl

theorem rawRootClause_eq {X : Type} {r : RawOracle X} {x : X}
    {m : Nat} {o : HiddenTree.Oracles m 3} (v : Fin m)
    (hact : ∀ p : Fin 3, r.active x v.val p.val = o.active v p) :
    rawRootClause r x v.val = (rootClause o v).relabel number := by
  unfold rawRootClause rootClause
  rw [clause_relabel_imp, rawRootPremises_eq v hact]
  rfl

theorem rawRootClauses_eq {X : Type} {r : RawOracle X} {x : X}
    {m : Nat} {o : HiddenTree.Oracles m 3} (h : r.Agrees x o) :
    rawRootClauses r x = (rootClauses o).relabel number := by
  unfold rawRootClauses rootClauses CNF.relabel
  rw [h.n_eq, ← map_val_finRange m, List.filter_map, List.map_map, List.map_map]
  have hfilt :
      (List.finRange m).filter (fun v : Fin m => r.rootOK x v.val) =
      (List.finRange m).filter (fun v : Fin m => o.rootOK v) := by
    apply List.filter_congr
    intro v _
    exact h.rootOK_eq v
  change ((List.finRange m).filter (fun v : Fin m => r.rootOK x v.val)).map
      (fun v : Fin m => rawRootClause r x v.val) =
    ((List.finRange m).filter (fun v : Fin m => o.rootOK v)).map
      (fun v : Fin m => (rootClause o v).relabel number)
  rw [hfilt]
  apply List.map_congr_left
  intro v _
  exact rawRootClause_eq v (h.active_eq v)

/-- Exact equality between `rawToCNF r x` and `HiddenTree.Horn.toCNFMap number o`
for every input `x` whose raw local tests agree with `o` on in-bounds indices. -/
theorem rawToCNF_eq {X : Type} {r : RawOracle X} {x : X}
    {m : Nat} {o : HiddenTree.Oracles m 3} (h : r.Agrees x o) :
    rawToCNF r x = toCNFMap number o := by
  unfold rawToCNF toCNFMap toCNF CNF.relabel
  rw [List.map_append]
  exact congrArg₂ (· ++ ·) (rawBranchClauses_eq h) (rawRootClauses_eq h)

/-- Exact equality between `rawRefutationCNF r x` and `HiddenTree.Horn.refutationCNFMap number o`
for every input `x` whose raw local tests agree with `o` on in-bounds indices. -/
theorem rawRefutationCNF_eq {X : Type} {r : RawOracle X} {x : X}
    {m : Nat} {o : HiddenTree.Oracles m 3} (h : r.Agrees x o) :
    rawRefutationCNF r x = refutationCNFMap number o := by
  unfold rawRefutationCNF refutationCNFMap refutationCNF CNF.relabel
  rw [List.map_cons]
  exact congrArg₂ List.cons rfl (rawToCNF_eq h)

/-! ### 7. Polynomial-time certificates into `encCNFOver encUnary` -/

@[fun_prop]
theorem computableInPolyTime_branchVar :
    ComputableInPolyTime (fun vp : Nat × Nat => branchVar vp.1 vp.2)
      (encProd encUnary encUnary) encUnary := by
  unfold branchVar
  have hv := fst encUnary encUnary
  have hp := snd encUnary encUnary
  exact unary_add' (unary_add' (const 1) (unary_mul' (const 3) hv)) hp

theorem computableInPolyTime_rawHasOtherActive {X : Type} {encX : X ↪ List Bool}
    {active : X → Nat → Nat → Bool}
    (hactive : ComputableInPolyTime (fun t : X × Nat × Nat => active t.1 t.2.1 t.2.2)
      (encProd encX (encProd encUnary encUnary)) encBool) :
    ComputableInPolyTime (fun t : X × Nat × Nat => rawHasOtherActive active t.1 t.2.1 t.2.2)
      (encProd encX (encProd encUnary encUnary)) encBool := by
  unfold rawHasOtherActive
  have hx := fst encX (encProd encUnary encUnary)
  have hu := (snd encX (encProd encUnary encUnary)).fst'
  have hq := (snd encX (encProd encUnary encUnary)).snd'
  exact anyConst ports3 fun k _ =>
    bool_and.comp ((ComputableInPolyTime.bne (const k) hq).prod
      (hactive.comp (hx.prod (hu.prod (const k)))))

theorem computableInPolyTime_rawEdgeGuardOfEdges {X : Type} {encX : X ↪ List Bool}
    {active leafEdge openEdge : X → Nat → Nat → Bool}
    (hactive : ComputableInPolyTime (fun t : X × Nat × Nat => active t.1 t.2.1 t.2.2)
      (encProd encX (encProd encUnary encUnary)) encBool)
    (hleaf : ComputableInPolyTime (fun t : X × Nat × Nat => leafEdge t.1 t.2.1 t.2.2)
      (encProd encX (encProd encUnary encUnary)) encBool)
    (hopen : ComputableInPolyTime (fun t : X × Nat × Nat => openEdge t.1 t.2.1 t.2.2)
      (encProd encX (encProd encUnary encUnary)) encBool) :
    ComputableInPolyTime
      (fun t : X × Nat × Nat × Nat =>
        rawEdgeGuardOfEdges active leafEdge openEdge t.1 t.2.1 t.2.2.1 t.2.2.2)
      (encProd encX (encProd encUnary (encProd encUnary encUnary))) encBool := by
  unfold rawEdgeGuardOfEdges
  have hx := fst encX (encProd encUnary (encProd encUnary encUnary))
  have hvuq := snd encX (encProd encUnary (encProd encUnary encUnary))
  have hv := hvuq.fst'
  have hu := hvuq.snd'.fst'
  have hq := hvuq.snd'.snd'
  have hcond := (computableInPolyTime_rawHasOtherActive hactive).comp (hx.prod (hu.prod hq))
  have hopen' := hopen.comp (hx.prod (hv.prod hu))
  have hleaf' := hleaf.comp (hx.prod (hv.prod hu))
  exact ite' hcond hopen' hleaf'

theorem computableInPolyTime_rawBranchPremises {X : Type} {encX : X ↪ List Bool}
    (r : RawOracle X) (hr : r.PolyTime encX) :
    ComputableInPolyTime (fun t : X × Nat × Nat => rawBranchPremises r t.1 t.2.1 t.2.2)
      (encProd encX (encProd encUnary encUnary)) (encList encUnary) := by
  unfold rawBranchPremises
  have hx := fst encX (encProd encUnary encUnary)
  have hu := (snd encX (encProd encUnary encUnary)).fst'
  have hq := (snd encX (encProd encUnary encUnary)).snd'
  exact mapFilterConst ports3
    (fun k _ => bool_and.comp
      ((ComputableInPolyTime.bne (const k) hq).prod
        (hr.active.comp (hx.prod (hu.prod (const k))))))
    (fun k _ => computableInPolyTime_branchVar.comp (hu.prod (const k)))

theorem computableInPolyTime_rawBranchClause {X : Type} {encX : X ↪ List Bool}
    (r : RawOracle X) (hr : r.PolyTime encX) :
    ComputableInPolyTime
      (fun t : (X × Nat × Nat) × Nat × Nat =>
        rawBranchClause r t.1.1 t.1.2.1 t.1.2.2 t.2.1 t.2.2)
      (encProd (encProd encX (encProd encUnary encUnary)) (encProd encUnary encUnary))
      (encClause encUnary) := by
  unfold rawBranchClause
  have h1 := fst (encProd encX (encProd encUnary encUnary)) (encProd encUnary encUnary)
  have h2 := snd (encProd encX (encProd encUnary encUnary)) (encProd encUnary encUnary)
  have hx := h1.fst'
  have hv := h1.snd'.fst'
  have hu := h1.snd'.snd'
  have hp := h2.fst'
  have hq := h2.snd'
  have hprem := (computableInPolyTime_rawBranchPremises r hr).comp (hx.prod (hu.prod hq))
  have hconcl := computableInPolyTime_branchVar.comp (hv.prod hp)
  exact (Clause.computableInPolyTime_imp encUnary).comp (hprem.prod hconcl)

theorem computableInPolyTime_rawBranchPair {X : Type} {encX : X ↪ List Bool}
    (r : RawOracle X) (hr : r.PolyTime encX) :
    ComputableInPolyTime (fun t : X × Nat × Nat => rawBranchPair r t.1 t.2.1 t.2.2)
      (encProd encX (encProd encUnary encUnary)) (encCNFOver encUnary) := by
  unfold rawBranchPair
  have hx := fst encX (encProd encUnary encUnary)
  have hv := (snd encX (encProd encUnary encUnary)).fst'
  have hu := (snd encX (encProd encUnary encUnary)).snd'
  have hp := hr.separate
  have hq := hr.separate.comp (hx.prod (hu.prod hv))
  have hplt := unary_lt' hp (const 3)
  have hqlt := unary_lt' hq (const 3)
  have hact := hr.active.comp (hx.prod (hu.prod hq))
  have hguard := hr.edgeGuard.comp (hx.prod (hv.prod (hu.prod hq)))
  have hcond :=
    bool_and.comp ((bool_and.comp ((bool_and.comp (hplt.prod hqlt)).prod hact)).prod hguard)
  have hclause := (computableInPolyTime_rawBranchClause r hr).comp (id'.prod (hp.prod hq))
  have hsing : ComputableInPolyTime
      (fun t : X × Nat × Nat =>
        [rawBranchClause r t.1 t.2.1 t.2.2 (r.separate t.1 t.2.1 t.2.2)
          (r.separate t.1 t.2.2 t.2.1)])
      (encProd encX (encProd encUnary encUnary)) (encCNFOver encUnary) :=
    (cons (encClause encUnary)).comp (hclause.prod (const []))
  exact ite' hcond hsing (const [])

theorem computableInPolyTime_rawBranchClauses {X : Type} {encX : X ↪ List Bool}
    (r : RawOracle X) (hr : r.PolyTime encX) :
    ComputableInPolyTime (rawBranchClauses r) encX (encCNFOver encUnary) := by
  unfold rawBranchClauses
  have hrangeOuter : ComputableInPolyTime (fun x : X => List.range (r.n x))
      encX (encList encUnary) :=
    range.comp hr.n
  have hrangeInner : ComputableInPolyTime (fun p : X × Nat => List.range (r.n p.1))
      (encProd encX encUnary) (encList encUnary) :=
    range.comp (hr.n.comp (fst encX encUnary))
  have hpairArg : ComputableInPolyTime
      (fun q : (X × Nat) × Nat => (q.1.1, q.1.2, q.2))
      (encProd (encProd encX encUnary) encUnary)
      (encProd encX (encProd encUnary encUnary)) :=
    ((fst (encProd encX encUnary) encUnary).fst').prod
      (((fst (encProd encX encUnary) encUnary).snd').prod (snd (encProd encX encUnary) encUnary))
  have hbodyInner : ComputableInPolyTime
      (fun q : (X × Nat) × Nat => rawBranchPair r q.1.1 q.1.2 q.2)
      (encProd (encProd encX encUnary) encUnary) (encCNFOver encUnary) :=
    (computableInPolyTime_rawBranchPair r hr).comp hpairArg
  have hinner : ComputableInPolyTime
      (fun p : X × Nat => (List.range (r.n p.1)).flatMap fun u => rawBranchPair r p.1 p.2 u)
      (encProd encX encUnary) (encCNFOver encUnary) :=
    flatMapWithInput hrangeInner hbodyInner
  exact flatMapWithInput hrangeOuter hinner

theorem computableInPolyTime_rawRootPremises {X : Type} {encX : X ↪ List Bool}
    (r : RawOracle X) (hr : r.PolyTime encX) :
    ComputableInPolyTime (fun t : X × Nat => rawRootPremises r t.1 t.2)
      (encProd encX encUnary) (encList encUnary) := by
  unfold rawRootPremises
  have hx := fst encX encUnary
  have hv := snd encX encUnary
  exact mapFilterConst ports3
    (fun p _ => hr.active.comp (hx.prod (hv.prod (const p))))
    (fun p _ => computableInPolyTime_branchVar.comp (hv.prod (const p)))

theorem computableInPolyTime_rawRootClause {X : Type} {encX : X ↪ List Bool}
    (r : RawOracle X) (hr : r.PolyTime encX) :
    ComputableInPolyTime (fun t : X × Nat => rawRootClause r t.1 t.2)
      (encProd encX encUnary) (encClause encUnary) := by
  unfold rawRootClause
  exact (Clause.computableInPolyTime_imp encUnary).comp
    ((computableInPolyTime_rawRootPremises r hr).prod (const 0))

theorem computableInPolyTime_rawRootClauses {X : Type} {encX : X ↪ List Bool}
    (r : RawOracle X) (hr : r.PolyTime encX) :
    ComputableInPolyTime (rawRootClauses r) encX (encCNFOver encUnary) := by
  unfold rawRootClauses
  have hfilt : ComputableInPolyTime
      (fun x : X => (List.range (r.n x)).filter fun v => r.rootOK x v)
      encX (encList encUnary) :=
    filterWithInput (range.comp hr.n) hr.rootOK
  exact mapWithInput hfilt (computableInPolyTime_rawRootClause r hr)

/-- Polynomial-time computability of the definite Horn CNF generator into `encCNFOver encUnary`. -/
theorem computableInPolyTime_rawToCNF {X : Type} {encX : X ↪ List Bool}
    (r : RawOracle X) (hr : r.PolyTime encX) :
    ComputableInPolyTime (rawToCNF r) encX (encCNFOver encUnary) := by
  unfold rawToCNF
  exact (listAppend (encClause encUnary)).comp
    ((computableInPolyTime_rawBranchClauses r hr).prod
      (computableInPolyTime_rawRootClauses r hr))

/-- Polynomial-time computability of the Horn refutation CNF generator into
`encCNFOver encUnary` (definitionally `encList (encList (encProd encUnary encBool))`). -/
theorem computableInPolyTime_rawRefutationCNF {X : Type} {encX : X ↪ List Bool}
    (r : RawOracle X) (hr : r.PolyTime encX) :
    ComputableInPolyTime (rawRefutationCNF r) encX (encCNFOver encUnary) := by
  unfold rawRefutationCNF
  exact (cons (encClause encUnary)).comp
    ((const ([(0, false)] : Clause Nat)).prod (computableInPolyTime_rawToCNF r hr))

/-! ### 8. Corollaries for total oracle families -/

/-- If a total family of 3-port hidden-tree oracles `o x : HiddenTree.Oracles (m x) 3`
agrees everywhere with polynomial-time raw local tests `r`, then `toCNFMap number (o x)`
is computable in polynomial time into `encCNFOver encUnary`. -/
theorem computableInPolyTime_toCNFMap {X : Type} {encX : X ↪ List Bool}
    (r : RawOracle X) (hr : r.PolyTime encX)
    {m : X → Nat} (o : (x : X) → HiddenTree.Oracles (m x) 3)
    (hagree : ∀ x, r.Agrees x (o x)) :
    ComputableInPolyTime (fun x => toCNFMap number (o x)) encX (encCNFOver encUnary) :=
  (computableInPolyTime_rawToCNF r hr).of_enc_eq fun x =>
    congrArg (encCNFOver encUnary) (rawToCNF_eq (hagree x)).symm

/-- If a total family of 3-port hidden-tree oracles `o x : HiddenTree.Oracles (m x) 3`
agrees everywhere with polynomial-time raw local tests `r`, then `refutationCNFMap number (o x)`
is computable in polynomial time into `encCNFOver encUnary`. -/
theorem computableInPolyTime_refutationCNFMap {X : Type} {encX : X ↪ List Bool}
    (r : RawOracle X) (hr : r.PolyTime encX)
    {m : X → Nat} (o : (x : X) → HiddenTree.Oracles (m x) 3)
    (hagree : ∀ x, r.Agrees x (o x)) :
    ComputableInPolyTime (fun x => refutationCNFMap number (o x)) encX (encCNFOver encUnary) :=
  (computableInPolyTime_rawRefutationCNF r hr).of_enc_eq fun x =>
    congrArg (encCNFOver encUnary) (rawRefutationCNF_eq (hagree x)).symm

end MapFolding.Rules
