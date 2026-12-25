import MapFolding.IndexedDiagramSAT

/-! Check the clauses used in a refutation of a static stack problem.

A comparison variable `v` names the two cells with indices `v / (2*n)`
and `v % (2*n)`, where a cell in row `r`, column `c` has index `r*n+c`.
A valid stack therefore defines a valuation for the entire core. The
checker recognizes clauses for irreflexivity, crease direction, totality,
transitivity, and noncrossing. Checking each one separately avoids
reducing the full cubic list of transitivity clauses in the kernel. -/

namespace MapFolding.StackCore

open Cslib.Logic.PL

private def decodeCell {n : Nat} (p : Nat) (hp : p < 2 * n) : Cell n :=
  (⟨p / n, Nat.div_lt_of_lt_mul (by omega)⟩, ⟨p % n, Nat.mod_lt _ (by omega)⟩)

private theorem decodeCell_inj {n : Nat} {p q : Nat} (hp : p < 2 * n) (hq : q < 2 * n)
    (eq : decodeCell p hp = decodeCell q hq) : p = q := by
  have hd : p / n = q / n := congrArg (fun c => c.1.val) eq
  have hm : p % n = q % n := congrArg (fun c => c.2.val) eq
  rw [← Nat.div_add_mod p n, ← Nat.div_add_mod q n, hd, hm]

private def rankOf {n : Nat} (rank : Ranking n) (p : Nat) : Nat :=
  if hp : p < 2 * n then (rank (decodeCell p hp)).val else 0

private theorem rankOf_eq {n : Nat} (rank : Ranking n) {p : Nat} (hp : p < 2 * n)
    {c : Cell n} (hc : decodeCell p hp = c) :
    rankOf rank p = (rank c).val := by
  simp only [rankOf, hp, dite_true, hc]

private def valOfRank {n : Nat} (rank : Ranking n) (v : Nat) : Bool :=
  decide (rankOf rank (v / (2 * n)) < rankOf rank (v % (2 * n)))

/-- Return the folded side only if the directed comparison goes from
the lower wall of the crease to the upper one. -/
private def creaseSide? {n : Nat} (mv : Assignment n) (a b : Nat) : Option Side :=
  if h1 : a + n = b then
    if h2 : b < 2 * n then
      if mv.firstBelow (.seam ⟨a, by omega⟩) then some .bottom else none
    else none
  else if h1 : b + n = a then
    if h2 : a < 2 * n then
      if !mv.firstBelow (.seam ⟨b, by omega⟩) then some .bottom else none
    else none
  else if h1 : a + 1 = b then
    if h2 : b < 2 * n then
      if h3 : a % n + 1 < n then
        let e : Crease n := .vertical ⟨a / n, Nat.div_lt_of_lt_mul (by omega)⟩ ⟨a % n, by omega⟩
        if mv.firstBelow e then some e.side else none
      else none
    else none
  else if h1 : b + 1 = a then
    if h2 : a < 2 * n then
      if h3 : b % n + 1 < n then
        let e : Crease n := .vertical ⟨b / n, Nat.div_lt_of_lt_mul (by omega)⟩ ⟨b % n, by omega⟩
        if !mv.firstBelow e then some e.side else none
      else none
    else none
  else none

private def checkClause {n : Nat} (mv : Assignment n) (c : Clause Nat) : Bool :=
  let m := 2 * n
  match c with
  | [(x, false)] => x / m == x % m
  | [(x, true)] => (creaseSide? mv (x / m) (x % m)).isSome
  | [(x, true), (y, true)] =>
    let a := x / m
    let b := x % m
    a < m && a != b && y / m == b && y % m == a
  | [(x, false), (y, false), (z, true)] =>
    let a := x / m
    let b := x % m
    let c := y % m
    y / m == b && z / m == a && z % m == c
  | [(x, false), (y, false), (z, false)] =>
    let a := x / m
    let c := x % m
    let b := y % m
    let d := z % m
    if y / m == c && z / m == b then
      match creaseSide? mv a b, creaseSide? mv c d with
      | some s1, some s2 => s1 == s2
      | _, _ => false
    else false
  | _ => false

/-- Every accepted clause holds under the comparison valuation of any valid stack. -/
def check {n : Nat} (mv : Assignment n) (core : CNF Nat) : Bool :=
  core.all (checkClause mv)

private theorem first_lt_second {n : Nat} {mv : Assignment n} {rank : Ranking n}
    (valid : ValidStack mv rank) (e : Crease n) (h : mv.firstBelow e = true) :
    (rank e.first).val < (rank e.second).val :=
  (valid.2.1 e).mpr h

private theorem second_lt_first {n : Nat} {mv : Assignment n} {rank : Ranking n}
    (valid : ValidStack mv rank) (e : Crease n) (h : mv.firstBelow e = false) :
    (rank e.second).val < (rank e.first).val := by
  have nlt : ¬ (rank e.first).val < (rank e.second).val := by
    intro lt
    have := (valid.2.1 e).mp lt
    simp [h] at this
  have ne : (rank e.first).val ≠ (rank e.second).val :=
    fun eq => e.first_ne_second (valid.1 _ _ (Fin.ext eq))
  omega

private theorem decodeCell_seam_first {n a : Nat} (ha : a < n) (hb : a < 2 * n) :
    decodeCell a hb = (Crease.seam ⟨a, ha⟩).first :=
  Prod.ext (Fin.ext (Nat.div_eq_of_lt ha)) (Fin.ext (Nat.mod_eq_of_lt ha))

private theorem decodeCell_seam_second {n a : Nat} (ha : a < n) (hb : a + n < 2 * n) :
    decodeCell (a + n) hb = (Crease.seam ⟨a, ha⟩).second := by
  refine Prod.ext (Fin.ext ?_) (Fin.ext ?_)
  · change (a + n) / n = 1
    rw [Nat.add_div_right a (by omega), Nat.div_eq_of_lt ha]
  · change (a + n) % n = a
    rw [Nat.add_mod_right, Nat.mod_eq_of_lt ha]

private theorem decodeCell_vert_first {n a : Nat} (ha : a < 2 * n) (h3 : a % n + 1 < n) :
    decodeCell a ha =
      (Crease.vertical ⟨a / n, Nat.div_lt_of_lt_mul (by omega)⟩ ⟨a % n, by omega⟩).first :=
  Prod.ext (Fin.ext rfl) (Fin.ext rfl)

private theorem decodeCell_vert_second {n a : Nat} (h2 : a + 1 < 2 * n) (h3 : a % n + 1 < n) :
    decodeCell (a + 1) h2 =
      (Crease.vertical ⟨a / n, Nat.div_lt_of_lt_mul (by omega)⟩ ⟨a % n, by omega⟩).second := by
  have hdiv : (a + 1) / n = a / n := by
    have hsplit : a + 1 = n * (a / n) + (a % n + 1) := by
      have := Nat.div_add_mod a n
      omega
    rw [hsplit, Nat.mul_add_div (by omega), Nat.div_eq_of_lt h3, Nat.add_zero]
  have hmod : (a + 1) % n = a % n + 1 := by
    have hsplit : a + 1 = n * (a / n) + (a % n + 1) := by
      have := Nat.div_add_mod a n
      omega
    rw [hsplit, Nat.mul_add_mod, Nat.mod_eq_of_lt h3]
  exact Prod.ext (Fin.ext hdiv) (Fin.ext hmod)

private theorem creaseSide_spec {n : Nat} {mv : Assignment n} {rank : Ranking n}
    (valid : ValidStack mv rank) {a b : Nat} {s : Side}
    (h : creaseSide? mv a b = some s) :
    ∃ e : Crease n, e.side = s ∧
      min (rank e.first).val (rank e.second).val = rankOf rank a ∧
      max (rank e.first).val (rank e.second).val = rankOf rank b ∧
      rankOf rank a < rankOf rank b := by
  unfold creaseSide? at h
  split at h
  next h1 =>
    split at h
    next h2 =>
      let e : Crease n := .seam ⟨a, by omega⟩
      cases hfb : mv.firstBelow e <;> simp [e, hfb] at h
      subst h
      have hlt := first_lt_second valid e hfb
      have ra : rankOf rank a = (rank e.first).val :=
        rankOf_eq rank (by omega) (decodeCell_seam_first (by omega) (by omega))
      have rb : rankOf rank b = (rank e.second).val := by
        subst h1
        exact rankOf_eq rank h2 (decodeCell_seam_second (by omega) h2)
      exact ⟨e, rfl, by rw [ra]; omega, by rw [rb]; omega, by rw [ra, rb]; exact hlt⟩
    next => simp at h
  next =>
    split at h
    next h1 =>
      split at h
      next h2 =>
        let e : Crease n := .seam ⟨b, by omega⟩
        cases hfb : mv.firstBelow e <;> simp [e, hfb] at h
        subst h
        have hlt := second_lt_first valid e hfb
        have ra : rankOf rank a = (rank e.second).val := by
          subst h1
          exact rankOf_eq rank h2 (decodeCell_seam_second (by omega) h2)
        have rb : rankOf rank b = (rank e.first).val :=
          rankOf_eq rank (by omega) (decodeCell_seam_first (by omega) (by omega))
        exact ⟨e, rfl, by rw [ra]; omega, by rw [rb]; omega, by rw [ra, rb]; exact hlt⟩
      next => simp at h
    next =>
      split at h
      next h1 =>
        split at h
        next h2 =>
          split at h
          next h3 =>
            let e : Crease n :=
              .vertical ⟨a / n, Nat.div_lt_of_lt_mul (by omega)⟩ ⟨a % n, by omega⟩
            cases hfb : mv.firstBelow e <;> simp [e, hfb] at h
            subst h
            have hlt := first_lt_second valid e hfb
            have ra : rankOf rank a = (rank e.first).val :=
              rankOf_eq rank (by omega) (decodeCell_vert_first (by omega) h3)
            have rb : rankOf rank b = (rank e.second).val := by
              subst h1
              exact rankOf_eq rank h2 (decodeCell_vert_second h2 h3)
            exact ⟨e, rfl, by rw [ra]; omega, by rw [rb]; omega, by rw [ra, rb]; exact hlt⟩
          next => simp at h
        next => simp at h
      next =>
        split at h
        next h1 =>
          split at h
          next h2 =>
            split at h
            next h3 =>
              let e : Crease n :=
                .vertical ⟨b / n, Nat.div_lt_of_lt_mul (by omega)⟩ ⟨b % n, by omega⟩
              cases hfb : mv.firstBelow e <;> simp [e, hfb] at h
              subst h
              have hlt := second_lt_first valid e hfb
              have ra : rankOf rank a = (rank e.second).val := by
                subst h1
                exact rankOf_eq rank h2 (decodeCell_vert_second h2 h3)
              have rb : rankOf rank b = (rank e.first).val :=
                rankOf_eq rank (by omega) (decodeCell_vert_first (by omega) h3)
              exact ⟨e, rfl, by rw [ra]; omega, by rw [rb]; omega, by rw [ra, rb]; exact hlt⟩
            next => simp at h
          next => simp at h
        next => simp at h

private theorem eval_of_checkClause {n : Nat} {mv : Assignment n} {rank : Ranking n}
    (valid : ValidStack mv rank) {c : Clause Nat} (ok : checkClause mv c = true) :
    c.eval (valOfRank rank) = true := by
  match c with
  | [(x, false)] =>
    have h : x / (2 * n) = x % (2 * n) := by simpa [checkClause] using ok
    simp [Clause.eval, Literal.eval, valOfRank, h]
  | [(x, true)] =>
    have h : (creaseSide? mv (x / (2 * n)) (x % (2 * n))).isSome = true := by
      simpa [checkClause] using ok
    obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp h
    obtain ⟨_, _, _, _, hlt⟩ := creaseSide_spec valid hs
    simp [Clause.eval, Literal.eval, valOfRank, hlt]
  | [(x, true), (y, true)] =>
    simp only [checkClause, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, beq_iff_eq] at ok
    obtain ⟨⟨⟨ha, hne⟩, hyd⟩, hym⟩ := ok
    have hb : x % (2 * n) < 2 * n := Nat.mod_lt x (by omega)
    have hrne : rankOf rank (x / (2 * n)) ≠ rankOf rank (x % (2 * n)) := by
      intro eq
      simp only [rankOf, ha, hb, dite_true] at eq
      exact hne (decodeCell_inj ha hb (valid.1 _ _ (Fin.ext eq)))
    simp only [Clause.eval, Literal.eval, List.any_cons, List.any_nil, Bool.or_false,
      Bool.or_eq_true, Bool.beq_to_eq, valOfRank, hyd, hym, decide_eq_true_eq]
    omega
  | [(x, false), (y, false), (z, true)] =>
    simp only [checkClause, Bool.and_eq_true, beq_iff_eq] at ok
    obtain ⟨⟨hyd, hzd⟩, hzm⟩ := ok
    simp only [Clause.eval, Literal.eval, List.any_cons, List.any_nil, Bool.or_false,
      Bool.or_eq_true, Bool.beq_to_eq, valOfRank, hyd, hzd, hzm, decide_eq_false_iff_not,
      decide_eq_true_eq]
    omega
  | [(x, false), (y, false), (z, false)] =>
    simp only [checkClause] at ok
    split at ok
    next hmatch =>
      simp only [Bool.and_eq_true, beq_iff_eq] at hmatch
      obtain ⟨hyd, hzd⟩ := hmatch
      cases h1 : creaseSide? mv (x / (2 * n)) (y % (2 * n)) with
      | none => simp [h1] at ok
      | some s1 =>
        cases h2 : creaseSide? mv (x % (2 * n)) (z % (2 * n)) with
        | none => simp [h1, h2] at ok
        | some s2 =>
          have hs : s1 = s2 := by simpa [h1, h2] using ok
          obtain ⟨e, heSide, heMin, heMax, _⟩ := creaseSide_spec valid h1
          obtain ⟨f, hfSide, hfMin, hfMax, _⟩ := creaseSide_spec valid h2
          have hnc : ¬ Crosses rank e f := valid.2.2 e f (heSide.trans (hs.trans hfSide.symm))
          simp only [Clause.eval, Literal.eval, List.any_cons, List.any_nil, Bool.or_false,
            Bool.or_eq_true, Bool.beq_to_eq, valOfRank, hyd, hzd, decide_eq_false_iff_not]
          by_contra hbad
          simp only [not_or, not_not] at hbad
          apply hnc
          unfold Crosses Alternates
          rw [heMin, heMax, hfMin, hfMax]
          exact Or.inl ⟨hbad.1, hbad.2.1, hbad.2.2⟩
    next => simp at ok
  | [] | [(_, _), (_, false)] | [(_, false), (_, true)]
  | [(_, true), _, _] | [_, (_, true), _] | _ :: _ :: _ :: _ :: _ =>
    simp [checkClause] at ok

/-- Refute `DiagramSAT.stackProblem mv` from any unsatisfiable core accepted by `check`. -/
theorem refute {n : Nat} {mv : Assignment n} {core : CNF Nat}
    (ok : check mv core = true) (bad : ¬ core.Satisfiable) :
    ¬ (GluingCandidate.DiagramSAT.stackProblem mv).Satisfiable := by
  intro sat
  obtain ⟨rank, valid⟩ := (GluingCandidate.DiagramSAT.stackProblem_satisfiable_iff mv).mp sat
  refine bad ⟨valOfRank rank, (CNF.eval_eq_true_iff _ _).mpr ?_⟩
  intro c cm
  exact eval_of_checkClause valid (List.all_eq_true.mp ok c cm)

end MapFolding.StackCore
