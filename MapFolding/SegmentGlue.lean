import MapFolding.RayDiagram

/-! Composition of the coverage and balance checks across gluing cuts.
The lower run may change from one piece of the segment to the next. -/

namespace MapFolding.RayDiagram

open RayMatching

/-- A gluing cut runs between markers. This keeps every visible ray in exactly
one of the two pieces it separates. -/
def ClearCut (runs : List Run) (cut : Nat) : Prop :=
  ∀ r ∈ runs, ∀ m ∈ r.marks, m.1 ≠ cut

/-- Splitting at a cut preserves full coverage exactly when both parts are covered. -/
theorem constrained_split (runs : List Run) (r : Run) {left cut right : Nat}
    (hl : left ≤ cut) (hr : cut ≤ right) :
    constrained runs r left right = (constrained runs r left cut &&
      constrained runs r cut right) := by
  apply Bool.eq_iff_iff.mpr
  rw [Bool.and_eq_true, constrained_iff, constrained_iff, constrained_iff]
  constructor
  · intro h
    exact ⟨fun x hx hc => h x hx (Nat.lt_of_lt_of_le hc hr),
      fun x hc hx => h x (Nat.le_trans hl hc) hx⟩
  · rintro ⟨lhs, rhs⟩ x hx hxr
    by_cases side : x < cut
    · exact lhs x hx side
    · exact rhs x (Nat.le_of_not_gt side) hxr

private theorem balanceWhere_split {p q s : Mark → Bool} (ms : List Mark)
    (partition : ∀ m ∈ ms, p m = (q m || s m))
    (disjoint : ∀ m ∈ ms, ¬ (q m = true ∧ s m = true)) :
    balanceWhere p ms = balanceWhere q ms + balanceWhere s ms := by
  induction ms with
  | nil => simp [balanceWhere, balance]
  | cons m ms ih =>
    have sumTail := ih (fun x hx => partition x (List.mem_cons_of_mem _ hx))
      (fun x hx => disjoint x (List.mem_cons_of_mem _ hx))
    have part := partition m List.mem_cons_self
    have apart := disjoint m List.mem_cons_self
    cases hq : q m <;> cases hs : s m
    · simp [hq, hs] at part
      simpa [balanceWhere, List.filter_cons, part, hq, hs] using sumTail
    · simp [hq, hs] at part
      simp only [balanceWhere, List.filter_cons, part, hq, hs, Bool.false_eq_true, ↓reduceIte, List.map_cons, balance]
        at sumTail ⊢
      omega
    · simp [hq, hs] at part
      simp only [balanceWhere, List.filter_cons, part, hq, hs, Bool.false_eq_true, ↓reduceIte, List.map_cons, balance]
        at sumTail ⊢
      omega
    · simp [hq, hs] at apart

/-- The N-minus-S balance adds across an artificial cut, even if lower runs
enter or leave the downward projection at that cut. -/
theorem visibleBalance_split (runs : List Run) (r : Run) {left cut right : Nat}
    (hl : left ≤ cut) (hr : cut ≤ right) (clear : ClearCut runs cut) :
    visibleBalance runs r left right =
      visibleBalance runs r left cut + visibleBalance runs r cut right := by
  let weight (a b : Nat) (low : Run) : Int :=
    balanceWhere (fun m => a < m.1 && m.1 < b && visible runs low r m.1) low.marks
  have split (low : Run) (mem : low ∈ runs) :
      weight left right low = weight left cut low + weight cut right low := by
    unfold weight
    apply balanceWhere_split
    · intro m hm
      have ne := clear low mem m hm
      by_cases v : visible runs low r m.1 = true
      · apply Bool.eq_iff_iff.mpr
        simp only [v, Bool.and_true, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
        omega
      · simp [Bool.eq_false_iff.mpr v]
    · intro m _ h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      omega
  have sumSplit (ls : List Run) (h : ∀ low ∈ ls, low ∈ runs) :
      (ls.map (weight left right)).sum =
        (ls.map (weight left cut)).sum + (ls.map (weight cut right)).sum := by
    induction ls with
    | nil => simp
    | cons low ls ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [split low (h low List.mem_cons_self),
        ih (fun low mem => h low (List.mem_cons_of_mem _ mem))]
      omega
  exact sumSplit runs (fun _ h => h)

/-- A finite subdivision of the interval. Each internal cut avoids every ray. -/
inductive Subdivision (runs : List Run) : Nat → Nat → List (Nat × Nat) → Prop where
  | one {l r : Nat} (nonempty : l < r) : Subdivision runs l r [(l, r)]
  | join {l c r : Nat} {xs ys : List (Nat × Nat)}
      (left : l ≤ c) (right : c ≤ r) (clear : ClearCut runs c) :
      Subdivision runs l c xs → Subdivision runs c r ys → Subdivision runs l r (xs ++ ys)

namespace Subdivision

/-- The balance and coverage of a whole segment are determined by the
balances and coverage flags of its pieces. -/
theorem summaries {runs : List Run} {l r : Nat} {pieces : List (Nat × Nat)}
    (h : Subdivision runs l r pieces) (upper : Run) :
    constrained runs upper l r = pieces.all (fun (a, b) => constrained runs upper a b) ∧
    visibleBalance runs upper l r = (pieces.map (fun (a, b) => visibleBalance runs upper a b)).sum := by
  induction h with
  | one => simp
  | join left right clear _ _ lhs rhs =>
    constructor
    · simp [constrained_split runs upper left right, lhs.1, rhs.1]
    · simp [visibleBalance_split runs upper left right clear, lhs.2, rhs.2]

/-- An exposed piece makes the full segment unconstrained. When every piece
is covered, the sum of their visible balances must be zero. -/
theorem check_iff {runs : List Run} {l r : Nat} {pieces : List (Nat × Nat)}
    (h : Subdivision runs l r pieces) (upper : Run) :
    (!constrained runs upper l r || visibleBalance runs upper l r == 0) = true ↔
      pieces.any (fun (a, b) => !constrained runs upper a b) = true ∨
        (pieces.map (fun (a, b) => visibleBalance runs upper a b)).sum = 0 := by
  rw [(h.summaries upper).1, (h.summaries upper).2, List.not_all_eq_any_not]
  simp only [Bool.or_eq_true, beq_iff_eq]

end Subdivision
end MapFolding.RayDiagram
