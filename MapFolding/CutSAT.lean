import MapFolding.DiagramCutAssembly
import CslibFrontier.Algorithms.Lean.DPLL

/-! Exact interleaving for fixed partial stacks on the two sides of a
diagram cut. Comparisons across distinct slots or within a piece are
already known. The other comparisons are variables with monotonicity
clauses and clauses forbidding alternation of mixed endpoints. -/

namespace MapFolding.DiagramCut

open GluingCandidate StackAssembly Cslib.Logic.PL

variable {n bound : Nat}

private abbrev Comparison (n : Nat) := Wall n × Wall n

private inductive Test (V : Type)
  | fixed : Bool → Test V
  | literal : Literal V → Test V

private def Test.eval {V : Type} (σ : V → Bool) : Test V → Bool
  | .fixed b => b
  | .literal l => l.eval σ

private def Test.forbiddenClause {V : Type} : List (Test V) → Option (Clause V)
  | [] => some []
  | .fixed false :: _ => none
  | .fixed true :: rest => forbiddenClause rest
  | .literal (v, b) :: rest => (forbiddenClause rest).map (fun c => (v, !b) :: c)

/-- Forbid the tests from all being true. A known false test makes the
constraint vacuous, and known true tests contribute no literals. -/
private def forbid {V : Type} (tests : List (Test V)) : CNF V :=
  (Test.forbiddenClause tests).toList

private theorem forbid_eval {V : Type} (tests : List (Test V)) (σ : V → Bool) :
    (forbid tests).eval σ = true ↔ ¬ (∀ t ∈ tests, t.eval σ = true) := by
  rw [← List.all_eq_true]
  induction tests with
  | nil => simp [forbid, Test.forbiddenClause]
  | cons test rest ih =>
    cases test with
    | fixed b =>
      cases b
      · simp [forbid, Test.forbiddenClause, Test.eval, List.all_cons]
      · simpa [forbid, Test.forbiddenClause, Test.eval, List.all_cons] using ih
    | literal l =>
      rcases l with ⟨v, b⟩
      cases h : Test.forbiddenClause rest with
      | none =>
        have fails : rest.all (Test.eval σ) ≠ true := ih.mp (by simp [forbid, h])
        simp [forbid, Test.forbiddenClause, h, fails]
      | some c =>
        have eval : c.eval σ = true ↔ rest.all (Test.eval σ) ≠ true := by
          simpa [forbid, h] using ih
        simp only [forbid, Test.forbiddenClause, h, Option.map_some, Option.toList_some,
          CNF.eval_cons, CNF.eval_nil, Bool.and_true, Clause.eval_cons, Bool.or_eq_true, eval,
          List.all_cons, Bool.and_eq_true, Test.eval, Literal.eval_mk, Bool.beq_to_eq]
        cases b <;> cases σ v <;> simp

private theorem forbid_width {V : Type} (tests : List (Test V)) {c : Clause V}
    (mem : c ∈ forbid tests) : c.length ≤ tests.length := by
  induction tests generalizing c with
  | nil => simp [forbid, Test.forbiddenClause] at mem; simp [mem]
  | cons test rest ih =>
    cases test with
    | fixed b =>
      cases b
      · simp [forbid, Test.forbiddenClause] at mem
      · exact (ih mem).trans (Nat.le_succ _)
    | literal l =>
      rcases l with ⟨v, b⟩
      cases eq : Test.forbiddenClause rest with
      | none => simp [forbid, Test.forbiddenClause, eq] at mem
      | some tail =>
        simp only [forbid, Test.forbiddenClause, eq, Option.map_some, Option.toList_some,
          List.mem_singleton] at mem
        subst c
        exact Nat.succ_le_succ (ih (by simp [forbid, eq]))

variable (a : WallAmalgamation (Wall n) bound)

private def precedesTest (p q : Wall n) : Test (Comparison n) :=
  if a.slot p < a.slot q then .fixed true
  else if a.slot p ≠ a.slot q then .fixed false
  else
    match a.owner p, a.owner q with
    | false, false => .fixed (decide (a.rank false p < a.rank false q))
    | true, true => .fixed (decide (a.rank true p < a.rank true q))
    | false, true => .literal ((p, q), true)
    | true, false => .literal ((q, p), false)

private theorem precedesTest_eval (choices : a.CrossComparisons) (p q : Wall n) :
    (precedesTest a p q).eval (fun r => choices.leftBefore r.1 r.2) = true ↔
      choices.Precedes p q := by
  by_cases before : a.slot p < a.slot q
  · simp [precedesTest, before, Test.eval, WallAmalgamation.CrossComparisons.Precedes]
  by_cases same : a.slot p = a.slot q
  · cases hp : a.owner p <;> cases hq : a.owner q
    · simpa [precedesTest, same, hp, hq, Test.eval] using
        (choices.precedes_iff_piece_lt (s := false) (Or.inr hp) (Or.inr hq)).symm
    · simpa [precedesTest, same, hp, hq, Test.eval, Literal.eval_mk] using
        (choices.precedes_iff_leftBefore hp hq same).symm
    · simpa [precedesTest, same, hp, hq, Test.eval, Literal.eval_mk] using
        (choices.precedes_iff_not_leftBefore hp hq same).symm
    · simpa [precedesTest, same, hp, hq, Test.eval] using
        (choices.precedes_iff_piece_lt (s := true) (Or.inr hp) (Or.inr hq)).symm
  · simp [precedesTest, before, same, Test.eval, WallAmalgamation.CrossComparisons.Precedes]

private def orderedEnds (s : Bool) (link : Wall n × Wall n) : Wall n × Wall n :=
  if a.rank s link.1 ≤ a.rank s link.2 then link else link.swap

private def avoidCross (s t : Bool) (l r : Wall n × Wall n) : CNF (Comparison n) :=
  let (p, q) := orderedEnds a s l
  let (u, v) := orderedEnds a t r
  forbid [precedesTest a p u, precedesTest a u q, precedesTest a q v] ++
    forbid [precedesTest a u p, precedesTest a p v, precedesTest a v q]

private theorem avoidCross_eval (choices : a.CrossComparisons) {s t : Bool} {l r : Wall n × Wall n}
    (hl₁ : a.InPiece s l.1) (hl₂ : a.InPiece s l.2) (hr₁ : a.InPiece t r.1) (hr₂ : a.InPiece t r.2) :
    (avoidCross a s t l r).eval (fun r => choices.leftBefore r.1 r.2) = true ↔
      ¬ linkCrosses choices.interleaving.coordinate l r := by
  let c := choices.interleaving.coordinate
  have endpoints (side : Bool) (e : Wall n × Wall n) (h₁ : a.InPiece side e.1) (h₂ : a.InPiece side e.2) :
      min (c e.1) (c e.2) = c (orderedEnds a side e).1 ∧
      max (c e.1) (c e.2) = c (orderedEnds a side e).2 := by
    by_cases h : a.rank side e.1 ≤ a.rank side e.2
    · have le : c e.1 ≤ c e.2 := le_of_not_gt (fun gt =>
        h.not_gt ((choices.interleaving.extends_order side h₂ h₁).mp gt))
      simp [orderedEnds, h, min_eq_left le, max_eq_right le]
    · have le : c e.2 ≤ c e.1 :=
        ((choices.interleaving.extends_order side h₂ h₁).mpr (lt_of_not_ge h)).le
      simp [orderedEnds, h, min_eq_right le, max_eq_left le]
  obtain ⟨loL, hiL⟩ := endpoints s l hl₁ hl₂
  obtain ⟨loR, hiR⟩ := endpoints t r hr₁ hr₂
  have compare (p q : Wall n) :
      (precedesTest a p q).eval (fun r => choices.leftBefore r.1 r.2) = true ↔ c p < c q :=
    (precedesTest_eval a choices p q).trans (choices.interleaving_coordinate_lt_iff p q).symm
  change _ ↔ ¬ Alternates (c l.1) (c l.2) (c r.1) (c r.2)
  simp only [avoidCross, CNF.eval_append, Bool.and_eq_true, forbid_eval, List.forall_mem_cons,
    compare, Alternates, loL, hiL, loR, hiR, not_or]
  simp

private theorem avoidCross_width {s t : Bool} {l r : Wall n × Wall n} {clause : Clause (Comparison n)}
    (mem : clause ∈ avoidCross a s t l r) : clause.length ≤ 3 := by
  simp only [avoidCross, List.mem_append] at mem
  rcases mem with h | h
  · exact forbid_width _ h
  · exact forbid_width _ h

private def walls (n : Nat) : List (Wall n) :=
  (List.finRange (n + 1)).flatMap fun i => [(false, i), (true, i)]

@[simp] private theorem mem_walls (p : Wall n) : p ∈ walls n := by
  rcases p with ⟨side, i⟩
  apply List.mem_flatMap.mpr
  exact ⟨i, by simp, by cases side <;> simp⟩

private def leftGuard (p q r : Wall n) : Prop :=
  a.owner p = false ∧ a.owner q = false ∧ a.owner r = true ∧
    a.slot p = a.slot q ∧ a.slot q = a.slot r ∧ a.rank false p < a.rank false q

private def rightGuard (p q r : Wall n) : Prop :=
  a.owner p = false ∧ a.owner q = true ∧ a.owner r = true ∧
    a.slot p = a.slot q ∧ a.slot q = a.slot r ∧ a.rank true q < a.rank true r

private instance (p q r : Wall n) : Decidable (leftGuard a p q r) := by
  unfold leftGuard
  infer_instance

private instance (p q r : Wall n) : Decidable (rightGuard a p q r) := by
  unfold rightGuard
  infer_instance

private def monotoneFormula : CNF (Comparison n) :=
  ((walls n).flatMap fun p => (walls n).flatMap fun q =>
    ((walls n).filter fun r => decide (leftGuard a p q r)).map fun r =>
      [((q, r), false), ((p, r), true)]) ++
  ((walls n).flatMap fun p => (walls n).flatMap fun q =>
    ((walls n).filter fun r => decide (rightGuard a p q r)).map fun r =>
      [((p, q), false), ((p, r), true)])

private theorem monotoneFormula_width {clause : Clause (Comparison n)}
    (mem : clause ∈ monotoneFormula a) : clause.length ≤ 2 := by
  simp only [monotoneFormula, List.mem_append] at mem
  rcases mem with h | h
  all_goals
    obtain ⟨_, _, h⟩ := List.mem_flatMap.mp h
    obtain ⟨_, _, h⟩ := List.mem_flatMap.mp h
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp h
    exact Nat.le_refl 2

private theorem monotoneFormula_eval (σ : Comparison n → Bool) :
    (monotoneFormula a).eval σ = true ↔
      (∀ p q r, leftGuard a p q r → σ (q, r) = true → σ (p, r) = true) ∧
      (∀ p q r, rightGuard a p q r → σ (p, q) = true → σ (p, r) = true) := by
  have implies (b c : Bool) : b = false ∨ c = true ↔ (b = true → c = true) := by
    cases b <;> simp
  simp only [monotoneFormula, CNF.eval_append, Bool.and_eq_true, CNF.eval_flatMap_eq_true_iff,
    CNF.eval_map_eq_true_iff, mem_walls, List.mem_filter, true_and, true_implies, decide_eq_true_eq,
    Clause.eval_cons, Clause.eval_nil, Bool.or_false,
    Literal.eval_mk, Bool.beq_to_eq, Bool.or_eq_true, implies]

private def decode (σ : Comparison n → Bool) (monotone : (monotoneFormula a).eval σ = true) :
    a.CrossComparisons where
  leftBefore p q := σ (p, q)
  left_mono := fun hp hq hr sp sq lt before =>
    ((monotoneFormula_eval a σ).mp monotone).1 _ _ _ ⟨hp, hq, hr, sp, sq, lt⟩ before
  right_mono := fun hp hq hr sp sq lt before =>
    ((monotoneFormula_eval a σ).mp monotone).2 _ _ _ ⟨hp, hq, hr, sp, sq, lt⟩ before

private theorem monotoneFormula_of_choices (choices : a.CrossComparisons) :
    (monotoneFormula a).eval (fun p => choices.leftBefore p.1 p.2) = true := by
  apply (monotoneFormula_eval a _).mpr
  constructor
  · rintro _ _ _ ⟨hp, hq, hr, sp, sq, lt⟩ h
    exact choices.left_mono hp hq hr sp sq lt h
  · rintro _ _ _ ⟨hp, hq, hr, sp, sq, lt⟩ h
    exact choices.right_mono hp hq hr sp sq lt h

section Diagram

variable {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
  {first : Bool} {cut : Nat} (orders : Orders first x height cut)
  (ordered : ∀ i, x (gapLeft word i) < x (gapRight word i))
  (injective : Function.Injective height)

private instance (s : Bool) (i : Fin (word.length + 1)) : Decidable (HasGap x cut s i) := by
  cases s <;> unfold HasGap <;> infer_instance

private def tunnelPair (i : Fin (n + 1)) : Wall n × Wall n := ((false, i), (true, i))

private def tunnelFormula : CNF (Comparison word.length) :=
  let a := orders.amalgamation ordered injective
  (List.finRange (word.length + 1)).flatMap fun i =>
    ((List.finRange (word.length + 1)).filter fun j =>
      decide (¬ ∃ s, HasGap x cut s i ∧ HasGap x cut s j)).flatMap fun j =>
        avoidCross a (a.owner (false, i)) (a.owner (false, j)) (tunnelPair i) (tunnelPair j)

private def linkFormula : CNF (Comparison word.length) :=
  let a := orders.amalgamation ordered injective
  (List.finRange word.length).flatMap fun j =>
    ((List.finRange word.length).filter fun k =>
      decide (j.val % 2 = k.val % 2 ∧ junctionSide x cut j ≠ junctionSide x cut k)).flatMap fun k =>
        [false, true].flatMap fun b => [false, true].flatMap fun c =>
          avoidCross a (junctionSide x cut j) (junctionSide x cut k) (link word.get j b) (link word.get k c)

/-- Cross-piece monotonicity, laminarity, and noncrossing for every
interleaving of the two fixed partial orders. -/
def cutFormula : CNF (Comparison word.length) :=
  monotoneFormula (orders.amalgamation ordered injective) ++
    tunnelFormula orders ordered injective ++ linkFormula orders ordered injective

/-- The two order constraints have width two, and forbidding an endpoint
alternation uses at most three literals. -/
theorem cutFormula_width {clause : Clause (Comparison word.length)}
    (mem : clause ∈ cutFormula orders ordered injective) : clause.length ≤ 3 := by
  simp only [cutFormula, List.mem_append] at mem
  rcases mem with (monotone | tunnels) | links
  · exact (monotoneFormula_width _ monotone).trans (by decide)
  · obtain ⟨_, _, h⟩ := List.mem_flatMap.mp tunnels
    obtain ⟨_, _, h⟩ := List.mem_flatMap.mp h
    exact avoidCross_width _ h
  · obtain ⟨_, _, h⟩ := List.mem_flatMap.mp links
    obtain ⟨_, _, h⟩ := List.mem_flatMap.mp h
    obtain ⟨_, _, h⟩ := List.mem_flatMap.mp h
    obtain ⟨_, _, h⟩ := List.mem_flatMap.mp h
    exact avoidCross_width _ h

private theorem tunnelFormula_eval (choices : (orders.amalgamation ordered injective).CrossComparisons) :
    (tunnelFormula orders ordered injective).eval (fun p => choices.leftBefore p.1 p.2) = true ↔
      ∀ i j : Fin (word.length + 1), (¬ ∃ s, HasGap x cut s i ∧ HasGap x cut s j) →
        LaminarTunnels (coordinateInterval choices.interleaving.coordinate i)
          (coordinateInterval choices.interleaving.coordinate j) := by
  let a := orders.amalgamation ordered injective
  let c := choices.interleaving.coordinate
  have low (i : Fin (word.length + 1)) : a.InPiece (a.owner (false, i)) (false, i) := Or.inr rfl
  have high (i : Fin (word.length + 1)) : a.InPiece (a.owner (false, i)) (true, i) := Or.inr rfl
  have wallOrder (i : Fin (word.length + 1)) : c (false, i) < c (true, i) :=
    (choices.interleaving.extends_order _ (low i) (high i)).mpr
      (orders.ordered _ i ((orders.amalgamation_in_piece_iff ordered injective).mp (low i)))
  have test {i j : Fin (word.length + 1)} (apart : ¬ ∃ s, HasGap x cut s i ∧ HasGap x cut s j) :
      (avoidCross a (a.owner (false, i)) (a.owner (false, j)) (tunnelPair i) (tunnelPair j)).eval
        (fun p => choices.leftBefore p.1 p.2) = true ↔
        LaminarTunnels (coordinateInterval c i) (coordinateInterval c j) := by
    rw [avoidCross_eval a choices (low i) (high i) (low j) (high j)]
    have here := (orders.amalgamation_in_piece_iff ordered injective).mp (low i)
    have ne : i ≠ j := by
      rintro rfl
      exact apart ⟨_, here, here⟩
    have distinct (b d : Bool) : c (b, i) ≠ c (d, j) := fun eq =>
      ne (congrArg Prod.snd (choices.interleaving.coordinate_injective eq))
    have iOrder := wallOrder i
    have jOrder := wallOrder j
    have ll := distinct false false
    have lh := distinct false true
    have hl := distinct true false
    have hh := distinct true true
    change ¬ Alternates (c (false, i)) (c (true, i)) (c (false, j)) (c (true, j)) ↔
      LaminarTunnels (coordinateInterval c i) (coordinateInterval c j)
    simp only [Alternates, min_eq_left iOrder.le, max_eq_right iOrder.le,
      min_eq_left jOrder.le, max_eq_right jOrder.le, LaminarTunnels, coordinateInterval, BelowTunnel, InsideTunnel]
    omega
  simp only [tunnelFormula, CNF.eval_flatMap_eq_true_iff, List.mem_finRange, List.mem_filter,
    true_and, true_implies, decide_eq_true_eq]
  exact ⟨fun h i j apart => (test apart).mp (h i j apart),
    fun h i j apart => (test apart).mpr (h i j apart)⟩

@[simp] private theorem mem_sides (b : Bool) : b ∈ [false, true] := by cases b <;> simp

private theorem linkFormula_eval (away : ∀ j : Fin word.length, x (markerPoint j) ≠ cut)
    (choices : (orders.amalgamation ordered injective).CrossComparisons) :
    (linkFormula orders ordered injective).eval (fun p => choices.leftBefore p.1 p.2) = true ↔
      ∀ j k : Fin word.length, j.val % 2 = k.val % 2 →
        junctionSide x cut j ≠ junctionSide x cut k → ∀ b c,
        ¬ linkCrosses choices.interleaving.coordinate (link word.get j b) (link word.get k c) := by
  let a := orders.amalgamation ordered injective
  have test (j k : Fin word.length) (b c : Bool) :
      (avoidCross a (junctionSide x cut j) (junctionSide x cut k)
        (link word.get j b) (link word.get k c)).eval (fun p => choices.leftBefore p.1 p.2) = true ↔
        ¬ linkCrosses choices.interleaving.coordinate (link word.get j b) (link word.get k c) := by
    obtain ⟨jl, jr⟩ := junction_gaps (away j) ordered
    obtain ⟨kl, kr⟩ := junction_gaps (away k) ordered
    exact avoidCross_eval a choices
      (orders.amalgamation_in_piece ordered injective jl) (orders.amalgamation_in_piece ordered injective jr)
      (orders.amalgamation_in_piece ordered injective kl) (orders.amalgamation_in_piece ordered injective kr)
  simp only [linkFormula, CNF.eval_flatMap_eq_true_iff, List.mem_finRange, List.mem_filter,
    mem_sides, true_and, true_implies, decide_eq_true_eq]
  exact ⟨fun h j k same opposite b c => (test j k b c).mp (h j k ⟨same, opposite⟩ b c),
    fun h j k pair b c => (test j k b c).mpr (h j k pair.1 pair.2 b c)⟩

private def decodeCut (away : ∀ j : Fin word.length, x (markerPoint j) ≠ cut)
    (σ : Comparison word.length → Bool) (evaluated : (cutFormula orders ordered injective).eval σ = true) :
    {merge : (orders.amalgamation ordered injective).Interleaving (Fintype.card (Wall word.length)) //
      Orders.MixedChecks x cut merge.coordinate} := by
  simp only [cutFormula, CNF.eval_append, Bool.and_eq_true] at evaluated
  obtain ⟨⟨monotone, tunnels⟩, links⟩ := evaluated
  let choices := decode (orders.amalgamation ordered injective) σ monotone
  exact ⟨choices.interleaving,
    ⟨(tunnelFormula_eval orders ordered injective choices).mp tunnels,
      (linkFormula_eval orders ordered injective away choices).mp links⟩⟩

/-- The SAT formula is satisfiable exactly when both fixed piece orders
extend to a compatible static stack. -/
theorem cutFormula_satisfiable_iff (away : ∀ j : Fin word.length, x (markerPoint j) ≠ cut) :
    (cutFormula orders ordered injective).Satisfiable ↔
      ∃ layout : TunnelWallOrder first word.get, RespectsTunnelNesting layout x height ∧
        ∀ s (p q : Wall word.length), HasGap x cut s p.2 → HasGap x cut s q.2 →
          (layout.wallRank p < layout.wallRank q ↔ orders.rank s p < orders.rank s q) := by
  constructor
  · rintro ⟨σ, evaluated⟩
    let result := decodeCut orders ordered injective away σ evaluated
    exact orders.exists_layout_of_interleaving ordered injective result.val away result.property
  · intro layout
    obtain ⟨choices, mixed⟩ := (orders.layout_iff_crossComparisons ordered injective away).mp layout
    refine ⟨fun p => choices.leftBefore p.1 p.2, ?_⟩
    simp only [cutFormula, CNF.eval_append, Bool.and_eq_true]
    exact ⟨⟨monotoneFormula_of_choices _ choices,
        (tunnelFormula_eval orders ordered injective choices).mpr mixed.laminar⟩,
      (linkFormula_eval orders ordered injective away choices).mpr mixed.links⟩

private def wallIndex (p : Wall n) : Fin (2 * (n + 1)) :=
  ⟨(if p.1 then n + 1 else 0) + p.2.val, by
    have h := p.2.isLt
    split <;> omega⟩

private theorem wallIndex_injective : Function.Injective (wallIndex (n := n)) := by
  rintro ⟨s, i⟩ ⟨t, j⟩ eq
  have same := congrArg Fin.val eq
  have ilt := i.isLt
  have jlt := j.isLt
  have sameSide : s = t := by cases s <;> cases t <;> simp [wallIndex] at same ⊢ <;> omega
  subst t
  refine Prod.ext rfl (Fin.ext ?_)
  cases s <;> simp [wallIndex] at same <;> omega

private def comparisonCode (p : Comparison n) : Nat :=
  (wallIndex p.1).val * (2 * (n + 1)) + (wallIndex p.2).val

private theorem comparisonCode_injective : Function.Injective (comparisonCode (n := n)) := by
  let size := 2 * (n + 1)
  have pos : 0 < size := by dsimp [size]; omega
  have left (p : Comparison n) : comparisonCode p / size = (wallIndex p.1).val := by
    change ((wallIndex p.1).val * size + (wallIndex p.2).val) / size = _
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ pos, Nat.div_eq_of_lt (wallIndex p.2).isLt, Nat.zero_add]
  have right (p : Comparison n) : comparisonCode p % size = (wallIndex p.2).val := by
    change ((wallIndex p.1).val * size + (wallIndex p.2).val) % size = _
    simpa only [Nat.mul_add_mod_self_right] using Nat.mod_eq_of_lt (wallIndex p.2).isLt
  intro p q eq
  exact Prod.ext (wallIndex_injective (Fin.ext (by rw [← left p, ← left q, eq])))
    (wallIndex_injective (Fin.ext (by rw [← right p, ← right q, eq])))

/-- Find a certified interleaving of the fixed piece orders using
cslib-frontier's verified DPLL solver. -/
def findInterleaving (away : ∀ j : Fin word.length, x (markerPoint j) ≠ cut) :
    Option {merge : (orders.amalgamation ordered injective).Interleaving (Fintype.card (Wall word.length)) //
      Orders.MixedChecks x cut merge.coordinate} :=
  match result : Cslib.Algorithms.Lean.DPLL.solve ((cutFormula orders ordered injective).relabel comparisonCode) with
  | .sat assignment =>
    let σ := assignment ∘ comparisonCode
    have evaluated : (cutFormula orders ordered injective).eval σ = true := by
      simpa only [CNF.eval_relabel] using Cslib.Algorithms.Lean.DPLL.solve_sat result
    some (decodeCut orders ordered injective away σ evaluated)
  | .unsat _ => none

/-- The cut solver succeeds exactly when a compatible static stack
extends the two fixed piece orders. -/
theorem findInterleaving_iff (away : ∀ j : Fin word.length, x (markerPoint j) ≠ cut) :
    (findInterleaving orders ordered injective away).isSome = true ↔
      ∃ layout : TunnelWallOrder first word.get, RespectsTunnelNesting layout x height ∧
        ∀ s (p q : Wall word.length), HasGap x cut s p.2 → HasGap x cut s q.2 →
          (layout.wallRank p < layout.wallRank q ↔ orders.rank s p < orders.rank s q) := by
  rw [← cutFormula_satisfiable_iff orders ordered injective away,
    ← CNF.satisfiable_relabel comparisonCode_injective, ← Cslib.Algorithms.Lean.DPLL.isSat_solve_iff]
  unfold findInterleaving
  split <;> rename_i result <;> simp [result, Cslib.Algorithms.Lean.DPLL.Result.isSat]

end Diagram

end MapFolding.DiagramCut
