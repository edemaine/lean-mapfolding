import MapFolding.TunnelLinkOrder
import MapFolding.RayMatching

/-! A chain of disjoint ray tunnels, with room to attach a crease at
either end on the folded side of the next cut. The rank of a tunnel
describes the order of both its walls. -/

namespace MapFolding.RayChain

open TunnelWallOrder

/-- A layer order on the (n+1) tunnels at the cuts of an open chain.
A true direction places the earlier tunnel below the later one. -/
structure Order (n : Nat) (advance : Nat → Bool) where
  rank : Nat → Nat
  distinct : ∀ {i j}, i ≤ n → j ≤ n → rank i = rank j → i = j
  step : ∀ j < n, if advance j then rank j < rank (j + 1) else rank (j + 1) < rank j
  links : ∀ {j k}, j < n → k < n → j ≠ k → j % 2 = k % 2 →
    ¬ Alternates (rank j) (rank (j + 1)) (rank k) (rank (k + 1))
  startFree : ∀ j < n, j % 2 = 1 → ¬ BetweenWalls (rank j) (rank (j + 1)) (rank 0)
  finishFree : ∀ j < n, j % 2 = n % 2 → ¬ BetweenWalls (rank j) (rank (j + 1)) (rank n)

private def collapse (pivot p : Nat) : Nat :=
  if p ≤ pivot then p else if p ≤ pivot + 2 then pivot else p - 2

private def keptCut (pivot j : Nat) : Nat := if j < pivot then j else j - 2

private def newCut (pivot j : Nat) : Prop := pivot ≤ j ∧ j < pivot + 2

private theorem collapse_center (pivot p : Nat) (lo : pivot ≤ p) (hi : p ≤ pivot + 2) :
    collapse pivot p = pivot := by
  by_cases eq : p = pivot
  · simp [collapse, eq]
  · simp [collapse, show ¬ p ≤ pivot by omega, hi]

private theorem collapse_last {n pivot : Nat} (hp : pivot ≤ n) : collapse pivot (n + 2) = n := by
  unfold collapse
  split <;> (try split) <;> omega

private theorem collapse_bound {n pivot p : Nat} (hp : pivot ≤ n) (bound : p ≤ n + 2) :
    collapse pivot p ≤ n := by
  unfold collapse
  split <;> (try split) <;> omega

private theorem kept_endpoints {pivot j : Nat} (old : ¬ newCut pivot j) :
    collapse pivot j = keptCut pivot j ∧ collapse pivot (j + 1) = keptCut pivot j + 1 := by
  unfold newCut at old
  by_cases before : j < pivot
  · have prior : j + 1 ≤ pivot := by omega
    simp only [keptCut, before, collapse, ↓reduceIte, show j ≤ pivot by omega, prior, true_and]
  · have after : pivot + 2 ≤ j := by omega
    have first : collapse pivot j = j - 2 := by unfold collapse; split <;> (try split) <;> omega
    have second : collapse pivot (j + 1) = j - 2 + 1 := by unfold collapse; split <;> (try split) <;> omega
    simpa only [keptCut, before, ↓reduceIte] using And.intro first second

private theorem kept_parity {pivot j : Nat} (old : ¬ newCut pivot j) :
    keptCut pivot j % 2 = j % 2 := by
  unfold newCut at old
  unfold keptCut
  split <;> omega

private theorem kept_different {pivot j k : Nat} (jOld : ¬ newCut pivot j) (kOld : ¬ newCut pivot k)
    (different : j ≠ k) : keptCut pivot j ≠ keptCut pivot k := by
  unfold newCut at jOld kOld
  unfold keptCut
  split <;> split <;> omega

private theorem distinct_cut_ends {j k : Nat} (different : j ≠ k) (side : j % 2 = k % 2) :
    j ≠ k ∧ j ≠ k + 1 ∧ j + 1 ≠ k ∧ j + 1 ≠ k + 1 := by
  omega

private def expandedRank (rank : Nat → Nat) (pivot : Nat) (up : Bool) (p : Nat) : Nat :=
  3 * rank (collapse pivot p) +
    if pivot ≤ p ∧ p ≤ pivot + 2 then (if up then p - pivot else pivot + 2 - p) else 0

private theorem expandedRank_offset (rank : Nat → Nat) (pivot : Nat) (up : Bool) (p : Nat) :
    3 * rank (collapse pivot p) ≤ expandedRank rank pivot up p ∧
      expandedRank rank pivot up p < 3 * rank (collapse pivot p) + 3 := by
  unfold expandedRank
  split <;> (try split) <;> omega

private theorem expandedRank_before {rank : Nat → Nat} {pivot p q : Nat} {up : Bool}
    (before : rank (collapse pivot p) < rank (collapse pivot q)) :
    expandedRank rank pivot up p < expandedRank rank pivot up q := by
  have pBound := expandedRank_offset rank pivot up p
  have qBound := expandedRank_offset rank pivot up q
  omega

private theorem expandedRank_center {rank : Nat → Nat} {pivot p q : Nat} {up : Bool}
    (pLo : pivot ≤ p) (pHi : p ≤ pivot + 2) (qLo : pivot ≤ q) (qHi : q ≤ pivot + 2) :
    expandedRank rank pivot up p < expandedRank rank pivot up q ↔
      (if up then p < q else q < p) := by
  simp only [expandedRank, collapse_center pivot p pLo pHi, collapse_center pivot q qLo qHi,
    pLo, pHi, qLo, qHi, and_self, ↓reduceIte]
  cases up <;> simp <;> omega

private theorem same_collapsed {pivot p q : Nat} (same : collapse pivot p = collapse pivot q)
    (different : p ≠ q) : (pivot ≤ p ∧ p ≤ pivot + 2) ∧ (pivot ≤ q ∧ q ≤ pivot + 2) := by
  unfold collapse at same
  repeat' first | split at same
  all_goals omega

private theorem expandedRank_distinct {n : Nat} {advance : Nat → Bool}
    (old : Order n advance) {pivot p q : Nat} {up : Bool} (hp : pivot ≤ n)
    (pBound : p ≤ n + 2) (qBound : q ≤ n + 2)
    (rankEq : expandedRank old.rank pivot up p = expandedRank old.rank pivot up q) : p = q := by
  have pOffset := expandedRank_offset old.rank pivot up p
  have qOffset := expandedRank_offset old.rank pivot up q
  have rankSame : old.rank (collapse pivot p) = old.rank (collapse pivot q) := by omega
  by_contra different
  have eq := old.distinct (collapse_bound hp pBound) (collapse_bound hp qBound) rankSame
  obtain ⟨⟨pLo, pHi⟩, ⟨qLo, qHi⟩⟩ := same_collapsed eq different
  have pq := expandedRank_center (rank := old.rank) (up := up) pLo pHi qLo qHi
  have qp := expandedRank_center (rank := old.rank) (up := up) qLo qHi pLo pHi
  rw [rankEq] at pq qp
  cases up <;> simp_all <;> omega

private theorem expandedRank_compare {n : Nat} {advance : Nat → Bool}
    (old : Order n advance) {pivot p q : Nat} {up : Bool} (hp : pivot ≤ n)
    (pBound : p ≤ n + 2) (qBound : q ≤ n + 2) (apart : collapse pivot p ≠ collapse pivot q) :
    expandedRank old.rank pivot up p < expandedRank old.rank pivot up q ↔
      old.rank (collapse pivot p) < old.rank (collapse pivot q) := by
  refine ⟨fun lt => (lt_of_le_of_ne (le_of_not_gt fun gt =>
    (expandedRank_before (up := up) gt).not_gt lt) fun eq =>
      apart (old.distinct (collapse_bound hp pBound) (collapse_bound hp qBound) eq)), expandedRank_before⟩


private theorem avoids_new_edge {n : Nat} {advance : Nat → Bool}
    (old : Order n advance) {pivot j p : Nat} {up : Bool} (hp : pivot ≤ n)
    (pBound : p ≤ n + 2) (new : newCut pivot j)
    (different : p ≠ j ∧ p ≠ j + 1) :
    ¬ BetweenWalls (expandedRank old.rank pivot up j)
      (expandedRank old.rank pivot up (j + 1)) (expandedRank old.rank pivot up p) := by
  obtain ⟨jLo, jHi⟩ := new
  have first := collapse_center pivot j jLo jHi.le
  have second := collapse_center pivot (j + 1) (by omega) (by omega)
  by_cases eq : collapse pivot p = pivot
  · obtain ⟨⟨pLo, pHi⟩, _⟩ := same_collapsed (eq.trans first.symm) different.1
    have pj := expandedRank_center (rank := old.rank) (up := up) pLo pHi jLo jHi.le
    have jp := expandedRank_center (rank := old.rank) (up := up) jLo jHi.le pLo pHi
    have pj' := expandedRank_center (rank := old.rank) (up := up) pLo pHi (q := j + 1) (by omega) (by omega)
    have j'p := expandedRank_center (rank := old.rank) (up := up) (p := j + 1) (by omega) (by omega) pLo pHi
    unfold BetweenWalls
    cases up <;> simp at pj jp pj' j'p <;> omega
  · have rankNe : old.rank (collapse pivot p) ≠ old.rank pivot := fun h =>
      eq (old.distinct (collapse_bound hp pBound) hp h)
    have ordered := lt_or_gt_of_ne rankNe
    unfold BetweenWalls
    rcases ordered with lt | gt
    · have left := expandedRank_before (rank := old.rank) (pivot := pivot) (up := up) (p := p) (q := j) (by simpa only [first] using lt)
      have right := expandedRank_before (rank := old.rank) (pivot := pivot) (up := up) (p := p) (q := j + 1) (by simpa only [second] using lt)
      omega
    · have left := expandedRank_before (rank := old.rank) (pivot := pivot) (up := up) (p := j) (q := p) (by simpa only [first] using gt)
      have right := expandedRank_before (rank := old.rank) (pivot := pivot) (up := up) (p := j + 1) (q := p) (by simpa only [second] using gt)
      omega

private theorem expandedRank_between_iff {n : Nat} {advance : Nat → Bool}
    (old : Order n advance) {pivot j p : Nat} {up : Bool}
    (hp : pivot ≤ n) (jBound : j < n + 2) (pBound : p ≤ n + 2)
    (kept : ¬ newCut pivot j)
    (apart : collapse pivot p ≠ keptCut pivot j ∧ collapse pivot p ≠ keptCut pivot j + 1) :
    BetweenWalls (expandedRank old.rank pivot up j) (expandedRank old.rank pivot up (j + 1))
      (expandedRank old.rank pivot up p) ↔
    BetweenWalls (old.rank (keptCut pivot j)) (old.rank (keptCut pivot j + 1)) (old.rank (collapse pivot p)) := by
  obtain ⟨jl, jr⟩ := kept_endpoints kept
  have left : collapse pivot p ≠ collapse pivot j := jl.symm ▸ apart.1
  have right : collapse pivot p ≠ collapse pivot (j + 1) := jr.symm ▸ apart.2
  unfold BetweenWalls
  rw [expandedRank_compare old hp jBound.le pBound left.symm,
    expandedRank_compare old hp pBound (by omega : j + 1 ≤ n + 2) right,
    expandedRank_compare old hp (by omega : j + 1 ≤ n + 2) pBound right.symm,
    expandedRank_compare old hp pBound jBound.le left, jl, jr]

private theorem no_alternates_of_between_agreement {a b c d : Nat}
    (agree : BetweenWalls a b c ↔ BetweenWalls a b d) : ¬ Alternates a b c d := by
  unfold Alternates BetweenWalls at *
  omega

private theorem kept_bound {n pivot j : Nat} (hp : pivot ≤ n) (jBound : j < n + 2)
    (kept : ¬ newCut pivot j) : keptCut pivot j < n := by
  obtain ⟨_, right⟩ := kept_endpoints kept
  have bound := collapse_bound hp (by omega : j + 1 ≤ n + 2)
  omega

private theorem expandedRank_noncrossing {n : Nat} {advance : Nat → Bool}
    (old : Order n advance) {pivot j k : Nat} {up : Bool}
    (hp : pivot ≤ n) (jBound : j < n + 2) (kBound : k < n + 2)
    (ne : j ≠ k) (side : j % 2 = k % 2) :
    ¬ Alternates (expandedRank old.rank pivot up j) (expandedRank old.rank pivot up (j + 1))
      (expandedRank old.rank pivot up k) (expandedRank old.rank pivot up (k + 1)) := by
  have oldNew {j k : Nat} (jPrime : newCut pivot j)
      (kBound : k < n + 2) (ne : j ≠ k) (side : j % 2 = k % 2) :
      ¬ Alternates (expandedRank old.rank pivot up j) (expandedRank old.rank pivot up (j + 1))
        (expandedRank old.rank pivot up k) (expandedRank old.rank pivot up (k + 1)) := by
    obtain ⟨a, b, c, d⟩ := distinct_cut_ends ne side
    exact no_alternates_of_between_agreement (iff_of_false
      (avoids_new_edge old hp kBound.le jPrime ⟨a.symm, c.symm⟩)
      (avoids_new_edge old hp (by omega) jPrime ⟨b.symm, d.symm⟩))
  by_cases jNew : newCut pivot j
  · by_cases kNew : newCut pivot k
    · unfold newCut at jNew kNew
      omega
    · exact oldNew jNew kBound ne side
  · by_cases kNew : newCut pivot k
    · exact fun h => oldNew kNew jBound ne.symm side.symm (Or.symm h)
    · have sideOld := (kept_parity jNew).trans (side.trans (kept_parity kNew).symm)
      have different := kept_different jNew kNew ne
      obtain ⟨a, b, c, d⟩ := distinct_cut_ends different sideOld
      have nc := old.links (kept_bound hp jBound jNew) (kept_bound hp kBound kNew) different sideOld
      have hj := kept_bound hp jBound jNew
      have hk := kept_bound hp kBound kNew
      have differentRank {p q : Nat} (pBound : p ≤ n) (qBound : q ≤ n) (ne : p ≠ q) :
          old.rank p ≠ old.rank q := fun eq => ne (old.distinct pBound qBound eq)
      have agreement := (not_alternates_iff_between_walls
        (differentRank hj.le hk.le a) (differentRank hj.le (by omega) b)
        (differentRank (by omega) hk.le c) (differentRank (by omega) (by omega) d)).mp nc
      obtain ⟨kl, kr⟩ := kept_endpoints kNew
      apply no_alternates_of_between_agreement
      rw [expandedRank_between_iff old hp jBound kBound.le jNew ⟨kl.symm ▸ a.symm, kl.symm ▸ c.symm⟩,
        expandedRank_between_iff old hp jBound (by omega : k + 1 ≤ n + 2) jNew ⟨kr.symm ▸ b.symm, kr.symm ▸ d.symm⟩,
        kl, kr]
      exact agreement

/-- Replace one tunnel by three consecutive tunnels in the layer order.
The two new cuts both advance in the same direction, so the joining
ports remain exposed and the new links do not cross the old links. -/
private def Order.expand {n : Nat} {advance advance' : Nat → Bool} (old : Order n advance)
    (pivot : Nat) (hp : pivot ≤ n) (up : Bool)
    (unchanged : ∀ j < n + 2, ¬ newCut pivot j → advance' j = advance (keptCut pivot j))
    (sameDirection : ∀ j, newCut pivot j → advance' j = up) :
    Order (n + 2) advance' := by
  refine ⟨expandedRank old.rank pivot up, expandedRank_distinct old hp, ?_,
    fun h k ne side => expandedRank_noncrossing old hp h k ne side, ?_, ?_⟩
  · intro j bound
    by_cases new : newCut pivot j
    · rw [sameDirection j new]
      obtain ⟨lo, hi⟩ := new
      have step := expandedRank_center (rank := old.rank) (up := up)
        lo hi.le (p := j) (q := j + 1) (by omega) (by omega)
      have reverse := expandedRank_center (rank := old.rank) (up := up)
        (p := j + 1) (q := j) (by omega) (by omega) lo hi.le
      cases up
      · exact reverse.mpr (by simp)
      · exact step.mpr (by simp)
    · rw [unchanged j bound new]
      obtain ⟨left, right⟩ := kept_endpoints new
      have step := old.step _ (kept_bound hp bound new)
      cases dir : advance (keptCut pivot j)
      · simp only [dir, Bool.false_eq_true, ↓reduceIte] at step ⊢
        exact expandedRank_before (by rw [left, right]; exact step)
      · simp only [dir, ↓reduceIte] at step ⊢
        exact expandedRank_before (by rw [left, right]; exact step)
  · intro j bound side
    by_cases new : newCut pivot j
    · exact avoids_new_edge old hp (by omega) new (by omega)
    · have parity := kept_parity new
      have notFirst : collapse pivot 0 ≠ keptCut pivot j ∧ collapse pivot 0 ≠ keptCut pivot j + 1 := by
        simp [collapse]
        omega
      rw [expandedRank_between_iff old hp bound (by omega) new notFirst]
      simpa [collapse] using old.startFree (keptCut pivot j) (kept_bound hp bound new) (parity.trans side)
  · intro j bound side
    by_cases new : newCut pivot j
    · exact avoids_new_edge old hp le_rfl new (by omega)
    · have parity := kept_parity new
      have oldBound := kept_bound hp bound new
      have notLast : collapse pivot (n + 2) ≠ keptCut pivot j ∧
          collapse pivot (n + 2) ≠ keptCut pivot j + 1 := by
        rw [collapse_last hp]
        omega
      rw [expandedRank_between_iff old hp bound le_rfl new notLast, collapse_last hp]
      exact old.finishFree (keptCut pivot j) oldBound (by omega)


open RayMatching

/-- The order at a ray switches with its color and with the orientation
inherited from the preceding rays. -/
def direction (first : Bool) (rays : List Ray) (j : Nat) : Bool :=
  ((rays[j]?.getD .north) == .north) ^^ (first ^^ decide (j % 2 = 1))

private theorem balance_of_constant (r : Ray) (rays : List Ray)
    (same : ∀ a ∈ rays, a = r) : balance rays = (rays.length : Int) * r.turn := by
  induction rays with
  | nil => simp [balance]
  | cons a rest ih =>
    have head := same a List.mem_cons_self
    rw [balance, head, ih (fun b hb => same b (List.mem_cons_of_mem _ hb))]
    simp [add_mul, Int.add_comm]

private theorem constant_or_opposite_pair (r : Ray) (tail : List Ray) :
    (∀ a ∈ tail, a = r) ∨ ∃ leading a b trailing, r :: tail = leading ++ a :: b :: trailing ∧ a ≠ b := by
  induction tail generalizing r with
  | nil => exact Or.inl (by simp)
  | cons a rest ih =>
    by_cases diff : r = a
    · subst a
      rcases ih r with same | ⟨leading, a, b, trailing, shape, opposite⟩
      · exact Or.inl (fun z hz => (List.mem_cons.mp hz).elim id (same z))
      · exact Or.inr ⟨r :: leading, a, b, trailing, congrArg (List.cons r) shape, opposite⟩
    · exact Or.inr ⟨[], r, a, rest, rfl, diff⟩

private theorem balance_removes_opposite {a b : Ray} (opposite : a ≠ b)
    (leading trailing : List Ray) :
    balance (leading ++ a :: b :: trailing) = balance (leading ++ trailing) := by
  cases a <;> cases b <;> simp_all [balance_append, balance, Ray.turn]

private theorem direction_kept (first : Bool) (leading trailing : List Ray) (a b : Ray)
    {j : Nat} (kept : ¬ newCut leading.length j) :
    direction first (leading ++ a :: b :: trailing) j =
      direction first (leading ++ trailing) (keptCut leading.length j) := by
  by_cases early : j < leading.length
  · simp [keptCut, early, direction, List.getElem?_append_left]
  · have after : leading.length + 2 ≤ j := by unfold newCut at kept; omega
    have kAfter : leading.length ≤ j - 2 := by omega
    have index : j - leading.length = (j - 2 - leading.length) + 1 + 1 := by omega
    have parity : (j - 2) % 2 = j % 2 := by omega
    simp only [keptCut, early, ↓reduceIte, direction, List.getElem?_append_right (by omega : leading.length ≤ j),
      List.getElem?_append_right kAfter, parity]
    rw [index, List.getElem?_cons_succ, List.getElem?_cons_succ]

private theorem direction_new (first : Bool) (leading trailing : List Ray) {a b : Ray}
    (opposite : a ≠ b) {j : Nat} (inserted : newCut leading.length j) :
    direction first (leading ++ a :: b :: trailing) j =
      direction first (leading ++ a :: b :: trailing) leading.length := by
  have two : j = leading.length ∨ j = leading.length + 1 := by unfold newCut at inserted; omega
  rcases two with rfl | rfl
  · rfl
  · have even : (leading.length + 1) % 2 = 1 ↔ leading.length % 2 ≠ 1 := by omega
    have one : leading.length + 1 - leading.length = 1 := by omega
    unfold direction
    rw [List.getElem?_append_right (by omega : leading.length ≤ leading.length + 1),
      List.getElem?_append_right le_rfl, one, Nat.sub_self, List.getElem?_cons_zero,
      show (a :: b :: trailing)[1]? = some b by rfl]
    cases a <;> cases b <;> cases first <;> by_cases parity : leading.length % 2 = 1 <;>
      simp_all

/-- A balanced chain has a noncrossing order with both end tunnels
exposed on the two exterior folded sides. -/
theorem exists_order_of_balance (first : Bool) (rays : List Ray) (balanced : balance rays = 0) :
    Nonempty (Order rays.length (direction first rays)) := by
  induction rays using (measure List.length).wf.induction with
  | h rays ih =>
    cases rays with
    | nil =>
      exact ⟨⟨id, fun _ _ eq => eq, fun _ h => (Nat.not_lt_zero _ h).elim,
        fun h _ _ _ => (Nat.not_lt_zero _ h).elim, fun _ h _ => (Nat.not_lt_zero _ h).elim,
        fun _ h _ => (Nat.not_lt_zero _ h).elim⟩⟩
    | cons r tail =>
      rcases constant_or_opposite_pair r tail with same | ⟨leading, a, b, trailing, eq, opposite⟩
      · have total := balance_of_constant r (r :: tail) (fun z hz =>
          (List.mem_cons.mp hz).elim id (same z))
        cases r <;> simp [balanced, Ray.turn] at total <;> omega
      · rw [eq] at balanced ⊢
        have shorter : (leading ++ trailing).length < (r :: tail).length := by
          rw [eq]
          simp
          omega
        have oldBalance : balance (leading ++ trailing) = 0 :=
          (balance_removes_opposite opposite leading trailing).symm.trans balanced
        obtain ⟨old⟩ := ih (leading ++ trailing) shorter oldBalance
        have len : (leading ++ a :: b :: trailing).length = (leading ++ trailing).length + 2 := by
          simp
          omega
        rw [len]
        exact ⟨old.expand leading.length (by simp)
          (direction first (leading ++ a :: b :: trailing) leading.length)
          (fun _ _ kept => direction_kept first leading trailing a b kept)
          (fun _ inserted => direction_new first leading trailing opposite inserted)⟩

/-- Balance forces the two exterior cut indices of a chain to have
opposite parity. -/
theorem even_length_of_balance {rays : List Ray} (balanced : balance rays = 0) : rays.length % 2 = 0 := by
  have parity (rays : List Ray) : balance rays % 2 = (rays.length : Int) % 2 := by
    induction rays with
    | nil => rfl
    | cons a rest ih =>
      cases a <;> simp only [balance, Ray.turn, List.length_cons, Int.natCast_succ] <;> omega
  have even := parity rays
  rw [balanced] at even
  omega


/-- An open chain can require exposure at either end independently. -/
structure EndOrder (n : Nat) (advance : Nat → Bool) (needStart needFinish : Prop) where
  rank : Nat → Nat
  distinct : ∀ {i j}, i ≤ n → j ≤ n → rank i = rank j → i = j
  step : ∀ j < n, if advance j then rank j < rank (j + 1) else rank (j + 1) < rank j
  links : ∀ {j k}, j < n → k < n → j ≠ k → j % 2 = k % 2 →
    ¬ Alternates (rank j) (rank (j + 1)) (rank k) (rank (k + 1))
  startFree : needStart → ∀ j < n, j % 2 = 1 → ¬ BetweenWalls (rank j) (rank (j + 1)) (rank 0)
  finishFree : needFinish → ∀ j < n, j % 2 = n % 2 → ¬ BetweenWalls (rank j) (rank (j + 1)) (rank n)

/-- An order exposing both ends can satisfy any subset of those
exposure requirements. -/
def Order.withEndRequirements {n : Nat} {advance : Nat → Bool} (old : Order n advance)
    (needStart needFinish : Prop) : EndOrder n advance needStart needFinish :=
  ⟨old.rank, old.distinct, old.step, old.links, fun _ => old.startFree, fun _ => old.finishFree⟩

def EndOrder.weaken {n : Nat} {advance : Nat → Bool} {needStart needFinish start' finish' : Prop}
    (old : EndOrder n advance needStart needFinish)
    (start : start' → needStart) (finish : finish' → needFinish) : EndOrder n advance start' finish' :=
  ⟨old.rank, old.distinct, old.step, old.links, fun h => old.startFree (start h),
    fun h => old.finishFree (finish h)⟩

private def opposite : Ray → Ray
  | .north => .south
  | .south => .north

private theorem balance_map_opposite (rays : List Ray) : balance (rays.map opposite) = -balance rays := by
  induction rays with
  | nil => rfl
  | cons a rest ih =>
    cases a <;> simp only [List.map_cons, balance, opposite, Ray.turn, ih] <;> omega

/-- Any ray chain admits an order exposing its first tunnel. Appending
opposite rays balances the chain, and restriction preserves exposure. -/
theorem exists_order_with_start_exposed (first : Bool) (rays : List Ray) :
    Nonempty (EndOrder rays.length (direction first rays) True False) := by
  let padded := rays ++ rays.map opposite
  have balanced : balance padded = 0 := by
    simp [padded, balance_append, balance_map_opposite]
  obtain ⟨old⟩ := exists_order_of_balance first padded balanced
  have len : rays.length ≤ padded.length := by simp [padded]
  refine ⟨⟨old.rank, fun p q => old.distinct (p.trans len) (q.trans len), ?_,
    fun pj pk => old.links (pj.trans_le len) (pk.trans_le len),
    fun _ j pj => old.startFree j (pj.trans_le len), False.elim⟩⟩
  intro j pj
  have step := old.step j (pj.trans_le len)
  simp only [direction, padded, List.getElem?_append_left pj] at step ⊢
  exact step

/-- Any ray chain admits an order exposing its last tunnel. Prepending
opposite rays balances the chain; the initial orientation accounts
for their parity. -/
theorem exists_order_with_finish_exposed (first : Bool) (rays : List Ray) :
    Nonempty (EndOrder rays.length (direction first rays) False True) := by
  let padding := rays.map opposite
  let padded := padding ++ rays
  let padFirst := first ^^ decide (padding.length % 2 = 1)
  have balanced : balance padded = 0 := by
    simp [padded, padding, balance_append, balance_map_opposite]
  have len : padded.length = padding.length + rays.length := List.length_append ..
  obtain ⟨old⟩ := exists_order_of_balance padFirst padded balanced
  let rank (p : Nat) := old.rank (padding.length + p)
  refine ⟨⟨rank, ?_, ?_, ?_, False.elim, ?_⟩⟩
  · intro i j pi pj same
    have eq := old.distinct (by rw [len]; omega) (by rw [len]; omega) same
    exact Nat.add_left_cancel eq
  · intro j pj
    have step := old.step (padding.length + j) (by rw [len]; omega)
    have atJ := List.getElem?_append_right (l₁ := padding) (l₂ := rays)
      (i := padding.length + j) (Nat.le_add_right _ _)
    rw [Nat.add_sub_cancel_left] at atJ
    have phase :
        (padFirst ^^ decide ((padding.length + j) % 2 = 1)) = (first ^^ decide (j % 2 = 1)) := by
      have parity : (padding.length + j) % 2 = (padding.length % 2 + j % 2) % 2 := by omega
      by_cases left : padding.length % 2 = 1 <;> by_cases right : j % 2 = 1 <;> cases first <;>
        simp_all [padFirst] <;> omega
    have dir : direction padFirst padded (padding.length + j) = direction first rays j := by
      unfold direction
      rw [show padded = padding ++ rays from rfl, atJ, phase]
    simpa only [rank, dir, Nat.add_assoc] using step
  · intro j k pj pk ne side
    have other : padding.length + j ≠ padding.length + k := fun eq => ne (Nat.add_left_cancel eq)
    have shifted : (padding.length + j) % 2 = (padding.length + k) % 2 := by omega
    simpa only [rank, Nat.add_assoc] using
      old.links (by rw [len]; omega) (by rw [len]; omega) other shifted
  · intro _ j pj side
    have shifted : (padding.length + j) % 2 = padded.length % 2 := by rw [len]; omega
    simpa only [rank, ← len, Nat.add_assoc] using
      old.finishFree (padding.length + j) (by rw [len]; omega) shifted

end MapFolding.RayChain
