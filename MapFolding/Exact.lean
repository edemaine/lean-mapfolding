import MapFolding.Stack
import CslibFrontier.Algorithms.Lean.DPLL

/-! An exact SAT reference solver for the static stack model. One variable
per ordered pair says whether the first square is below the second. -/

namespace MapFolding.Exact

open Cslib.Logic.PL

variable {n : Nat}

abbrev Comparison (n : Nat) := Cell n × Cell n

private def order (mv : Assignment n) (e : Crease n) : Comparison n :=
  if mv.firstBelow e then (e.first, e.second) else (e.second, e.first)

private def positive (a b : Cell n) : Literal (Comparison n) := ((a, b), true)

private def negative (a b : Cell n) : Literal (Comparison n) := ((a, b), false)

/-- The order is irreflexive, total on different cells, and transitive.
A crease contributes a required directed comparison, and any same-side pair
of creases forbids both interleavings of its directed endpoints. -/
def formula (mv : Assignment n) : CNF (Comparison n) :=
  let all := cells n
  let edges := creases n
  (all.map fun a => [negative a a]) ++
  (all.flatMap fun a => (all.filter fun b => b != a).map fun b => [positive a b, positive b a]) ++
  (all.flatMap fun a => all.flatMap fun b => all.map fun c =>
    [negative a b, negative b c, positive a c]) ++
  (edges.map fun e => [positive (order mv e).1 (order mv e).2]) ++
  (edges.flatMap fun e =>
    (edges.filter fun f => decide (e.side = f.side)).flatMap fun f =>
      let (a, b) := order mv e
      let (c, d) := order mv f
      [[negative a c, negative c b, negative b d], [negative c a, negative a d, negative d b]])

private structure IsStackOrder (mv : Assignment n) (below : Cell n → Cell n → Prop) : Prop where
  irrefl : ∀ a, ¬ below a a
  total : ∀ a b, b ≠ a → below a b ∨ below b a
  trans : ∀ a b c, below a b → below b c → below a c
  crease : ∀ e, below (order mv e).1 (order mv e).2
  noncross : ∀ e f, e.side = f.side →
    let (a, b) := order mv e
    let (c, d) := order mv f
    ¬ (below a c ∧ below c b ∧ below b d) ∧ ¬ (below c a ∧ below a d ∧ below d b)

private theorem formula_eval (mv : Assignment n) (σ : Comparison n → Bool) :
    (formula mv).eval σ = true ↔ IsStackOrder mv (fun a b => σ (a, b) = true) := by
  simp only [formula, CNF.eval_append, Bool.and_eq_true, CNF.eval_flatMap_eq_true_iff,
    CNF.eval_map_eq_true_iff, mem_cells, mem_creases, true_implies, List.mem_filter,
    bne_iff_ne, decide_eq_true_eq, true_and, CNF.eval_cons, CNF.eval_nil, Bool.and_true,
    Clause.eval_cons, Clause.eval_nil, Bool.or_false, positive, negative, Literal.eval_mk,
    Bool.beq_to_eq, Bool.or_eq_true, ← Bool.not_eq_true]
  constructor
  · rintro ⟨⟨⟨⟨irr, tot⟩, trans⟩, crease⟩, nc⟩
    constructor
    · exact irr
    · exact tot
    · intro a b c ab bc
      simpa [ab, bc] using trans a b c
    · exact crease
    · intro e f same
      simpa only [not_and_or, or_assoc] using nc e f same
  · intro h
    refine ⟨⟨⟨⟨h.irrefl, h.total⟩, ?_⟩, h.crease⟩, ?_⟩
    · intro a b c
      by_cases ab : σ (a, b) = true <;> by_cases bc : σ (b, c) = true <;>
        simp [ab, bc, h.trans a b c]
    · intro e f same
      simpa only [not_and_or, or_assoc] using h.noncross e f same

private theorem crosses_order (mv : Assignment n) (rank : Ranking n) (e f : Crease n)
    (he : rank (order mv e).1 < rank (order mv e).2)
    (hf : rank (order mv f).1 < rank (order mv f).2) :
    Crosses rank e f ↔
      let (a, b) := order mv e
      let (c, d) := order mv f
      (rank a < rank c ∧ rank c < rank b ∧ rank b < rank d) ∨
        (rank c < rank a ∧ rank a < rank d ∧ rank d < rank b) := by
  unfold Crosses
  have interval (g : Crease n) (bounds : rank (order mv g).1 < rank (order mv g).2) :
      min (rank g.first).val (rank g.second).val = (rank (order mv g).1).val ∧
      max (rank g.first).val (rank g.second).val = (rank (order mv g).2).val := by
    cases h : mv.firstBelow g
    · have le : (rank g.second).val ≤ (rank g.first).val := by
        simpa [order, h, Fin.lt_def] using bounds.le
      simp [order, h, Nat.min_eq_right le, Nat.max_eq_left le]
    · have le : (rank g.first).val ≤ (rank g.second).val := by
        simpa [order, h, Fin.lt_def] using bounds.le
      simp [order, h, Nat.min_eq_left le, Nat.max_eq_right le]
  simp only [Alternates, (interval e he).1, (interval e he).2,
    (interval f hf).1, (interval f hf).2, Fin.lt_def]


private theorem length_cells (n : Nat) : (cells n).length = 2 * n := by
  simp [cells, List.length_flatMap, List.map_const', Nat.two_mul]

private def layers {mv : Assignment n} (σ : Comparison n → Bool)
    (h : IsStackOrder mv (fun a b => σ (a, b) = true)) : Ranking n :=
  fun b => ⟨((cells n).filter (fun a => σ (a, b))).length, by
    rw [← length_cells]
    exact List.length_filter_lt_length_iff_exists.mpr ⟨b, mem_cells b, h.irrefl b⟩⟩

private theorem layers_increasing {mv : Assignment n} {σ : Comparison n → Bool}
    (h : IsStackOrder mv (fun a b => σ (a, b) = true)) {a b : Cell n} (ab : σ (a, b) = true) :
    layers σ h a < layers σ h b := by
  change ((cells n).filter (fun x => σ (x, a))).length <
    ((cells n).filter (fun x => σ (x, b))).length
  have inter : ((cells n).filter (fun x => σ (x, b))).filter (fun x => σ (x, a)) =
      (cells n).filter (fun x => σ (x, a)) := by
    rw [List.filter_filter]
    apply List.filter_congr
    intro x _
    by_cases xa : σ (x, a) = true
    · simp [xa, h.trans x a b xa ab]
    · simp [xa]
  rw [← inter]
  exact List.length_filter_lt_length_iff_exists.mpr
    ⟨a, List.mem_filter.mpr ⟨mem_cells a, ab⟩, h.irrefl a⟩

private theorem layers_lt_iff {mv : Assignment n} {σ : Comparison n → Bool}
    (h : IsStackOrder mv (fun a b => σ (a, b) = true)) (a b : Cell n) :
    layers σ h a < layers σ h b ↔ σ (a, b) = true := by
  refine ⟨fun lt => ?_, layers_increasing h⟩
  have distinct : b ≠ a := fun eq => by subst b; exact (Fin.lt_irrefl _) lt
  rcases h.total a b distinct with ab | ba
  · exact ab
  · exact False.elim (Nat.lt_asymm lt (layers_increasing h ba))

private theorem crease_of_stack {mv : Assignment n} {rank : Ranking n}
    (h : ValidStack mv rank) (e : Crease n) : rank (order mv e).1 < rank (order mv e).2 := by
  have label := h.2.1 e
  unfold order
  split
  next he => exact label.mpr he
  next he =>
    have ne : (rank e.first).val ≠ (rank e.second).val :=
      fun eq => e.first_ne_second (h.1 _ _ (Fin.ext eq))
    have nlt := fun lt => he (label.mp lt)
    change ¬ (rank e.first).val < (rank e.second).val at nlt
    change (rank e.second).val < (rank e.first).val
    omega

private theorem order_of_stack {mv : Assignment n} {rank : Ranking n} (h : ValidStack mv rank) :
    IsStackOrder mv (fun a b => rank a < rank b) where
  irrefl _ := Fin.lt_irrefl _
  total a b ne := by
    rcases Nat.lt_trichotomy (rank a).val (rank b).val with lt | eq | gt
    · exact Or.inl lt
    · exact False.elim (ne (h.1 a b (Fin.ext eq)).symm)
    · exact Or.inr gt
  trans _ _ _ := Nat.lt_trans
  crease := crease_of_stack h
  noncross e f same := by
    have iffCross := crosses_order mv rank e f (crease_of_stack h e) (crease_of_stack h f)
    exact not_or.mp (fun hor => h.2.2 e f same (iffCross.mpr hor))

private theorem stack_of_order {mv : Assignment n} {σ : Comparison n → Bool}
    (h : IsStackOrder mv (fun a b => σ (a, b) = true)) : ValidStack mv (layers σ h) := by
  let rank := layers σ h
  have respects := layers_lt_iff h
  have directed (e : Crease n) : rank (order mv e).1 < rank (order mv e).2 :=
    (respects _ _).mpr (h.crease e)
  refine ⟨?_, ?_, ?_⟩
  · intro a b eq
    by_contra ne
    rcases h.total a b (Ne.symm ne) with ab | ba
    · have lt := (respects a b).mpr ab
      rw [eq] at lt
      exact Fin.lt_irrefl _ lt
    · have lt := (respects b a).mpr ba
      rw [eq] at lt
      exact Fin.lt_irrefl _ lt
  · intro e
    have hd := directed e
    unfold order at hd
    by_cases label : mv.firstBelow e = true
    · simpa [label] using hd
    · simp [label] at hd ⊢
      exact hd.le
  · intro e f same crosses
    have h' := (crosses_order mv rank e f (directed e) (directed f)).mp crosses
    have rlt (a b : Cell n) : rank a < rank b ↔ σ (a, b) = true := respects a b
    simp only [rlt] at h'
    exact (not_or.mpr (h.noncross e f same)) h'

theorem formula_satisfiable_iff (mv : Assignment n) :
    (formula mv).Satisfiable ↔ FlatFoldable mv := by
  constructor
  · rintro ⟨σ, sat⟩
    exact ⟨_, stack_of_order ((formula_eval mv σ).mp sat)⟩
  · rintro ⟨rank, sat⟩
    let σ : Comparison n → Bool := fun (a, b) => decide (rank a < rank b)
    exact ⟨σ, (formula_eval mv σ).mpr (by simpa [σ] using order_of_stack sat)⟩

private def pairIndex {m k : Nat} (p : Fin m × Fin k) : Fin (m * k) :=
  ⟨p.1.val * k + p.2.val, by
    have row := Nat.mul_le_mul_right k p.1.isLt
    rw [Nat.succ_mul] at row
    have col := p.2.isLt
    omega⟩

private theorem pairIndex_injective {m k : Nat} : Function.Injective (@pairIndex m k) := by
  intro p q eq
  have row (u : Fin m × Fin k) : (pairIndex u).val / k = u.1.val := by
    change (u.1.val * k + u.2.val) / k = u.1.val
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.zero_lt_of_lt u.2.isLt),
      Nat.div_eq_of_lt u.2.isLt, Nat.zero_add]
  have col (u : Fin m × Fin k) : (pairIndex u).val % k = u.2.val := by
    change (u.1.val * k + u.2.val) % k = u.2.val
    simp [Nat.mod_eq_of_lt u.2.isLt]
  exact Prod.ext (Fin.ext (by rw [← row p, ← row q, eq]))
    (Fin.ext (by rw [← col p, ← col q, eq]))

private def code (p : Comparison n) : Nat :=
  (pairIndex (pairIndex p.1, pairIndex p.2)).val

private theorem code_injective : Function.Injective (code (n := n)) := by
  intro x y h
  have eq := Prod.mk.inj (pairIndex_injective (Fin.ext h))
  exact Prod.ext (pairIndex_injective eq.1) (pairIndex_injective eq.2)

/-- Decide static flat foldability with cslib-frontier's verified DPLL solver. -/
def solve (mv : Assignment n) : Bool :=
  (Cslib.Algorithms.Lean.DPLL.solve ((formula mv).relabel code)).isSat

theorem solve_iff (mv : Assignment n) : solve mv = true ↔ FlatFoldable mv := by
  rw [solve, Cslib.Algorithms.Lean.DPLL.isSat_solve_iff,
    CNF.satisfiable_relabel code_injective, formula_satisfiable_iff]


/-- Recover a certified layer order by counting each cell's predecessors in
the satisfying assignment. -/
def findStack (mv : Assignment n) : Option {rank : Ranking n // ValidStack mv rank} :=
  match h : Cslib.Algorithms.Lean.DPLL.solve ((formula mv).relabel code) with
  | .sat σ =>
    let assignment := σ ∘ code
    have evaluated : (formula mv).eval assignment = true := by
      simpa only [CNF.eval_relabel] using Cslib.Algorithms.Lean.DPLL.solve_sat h
    let order := (formula_eval mv assignment).mp evaluated
    some ⟨layers assignment order, stack_of_order order⟩
  | .unsat _ => none

theorem findStack_iff (mv : Assignment n) : (findStack mv).isSome = true ↔ FlatFoldable mv := by
  rw [← solve_iff mv, solve, findStack]
  split <;> rename_i eq <;> simp [eq, Cslib.Algorithms.Lean.DPLL.Result.isSat]

end MapFolding.Exact
