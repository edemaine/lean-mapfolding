import MapFolding.RayDiagram

/-! The virtual frames used by the left-to-right stack construction.
Only a gap with an empty slab below it can replace its pending frames.
On covered gaps the push/pop rule must finish with no pending frames. -/

namespace MapFolding.RayDiagram.Sweep

open RayMatching

def advance : List Ray → Ray → List Ray
  | [], r => [r]
  | s :: ss, r => if r = s then r :: s :: ss else ss

def Uniform (stack : List Ray) : Prop :=
  ∀ r ∈ stack, ∀ s ∈ stack, r = s

private theorem opposite {r s : Ray} (ne : r ≠ s) : r.turn + s.turn = 0 := by
  cases r <;> cases s <;> first | contradiction | rfl

theorem advance_balance (stack : List Ray) (r : Ray) :
    balance (advance stack r) = balance stack + r.turn := by
  cases stack with
  | nil => simp [advance, balance]
  | cons s ss =>
    simp only [advance, balance]
    split
    · simp only [balance]; omega
    · next h => have := opposite h; omega

theorem Uniform.advance {stack : List Ray} (same : Uniform stack) (r : Ray) :
    Uniform (Sweep.advance stack r) := by
  cases stack with
  | nil => simp [Sweep.advance, Uniform]
  | cons s ss =>
    simp only [Sweep.advance]
    split
    · subst r
      intro a ha b hb
      exact same a (by simpa using ha) b (by simpa using hb)
    · exact fun a ha b hb => same a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb)

theorem run_balance (stack rays : List Ray) :
    balance (rays.foldl advance stack) = balance stack + balance rays := by
  induction rays generalizing stack with
  | nil => simp [balance]
  | cons r rs ih => rw [List.foldl_cons, ih, advance_balance, balance]; omega

theorem Uniform.run {stack : List Ray} (same : Uniform stack) (rays : List Ray) :
    Uniform (rays.foldl Sweep.advance stack) := by
  induction rays generalizing stack with
  | nil => exact same
  | cons r rs ih => exact ih (same.advance r)

private theorem constant_balance (r : Ray) (xs : List Ray) (h : ∀ s ∈ xs, s = r) :
    balance xs = xs.length * r.turn := by
  induction xs with
  | nil => simp [balance]
  | cons s ss ih =>
    rw [balance, h s List.mem_cons_self, ih (fun a ha => h a (List.mem_cons_of_mem _ ha))]
    cases r <;> simp [Ray.turn] <;> omega

theorem Uniform.empty_iff {xs : List Ray} (h : Uniform xs) :
    xs = [] ↔ balance xs = 0 := by
  constructor
  · rintro rfl; rfl
  · intro zero
    cases xs with
    | nil => rfl
    | cons r rs =>
      rw [constant_balance r _ (fun a ha => h a ha r List.mem_cons_self)] at zero
      cases r <;> simp [Ray.turn] at zero <;> omega

/-- Returning along the opposite page with the opposite sign reaches
the protected side of a previously opened frame. -/
def highSide (page : Bool) (r : Ray) : Bool := page ^^ (r == .north)

theorem pop_side {r s : Ray} (ne : r ≠ s) (page : Bool) :
    highSide (!page) s = highSide page r := by
  cases r <;> cases s <;> cases page <;> first | contradiction | rfl

def preload (rays : List Ray) : List Ray :=
  (rays.map (fun r => if r = .north then Ray.south else Ray.north)).foldl advance []

theorem preload_spec (rays : List Ray) :
    Uniform (preload rays) ∧ rays.foldl advance (preload rays) = [] := by
  have empty : Uniform [] := by simp [Uniform]
  have neg : balance (rays.map (fun r => if r = .north then Ray.south else Ray.north)) =
      -balance rays := by
    induction rays with
    | nil => rfl
    | cons r rs ih =>
      rw [List.map_cons, balance, ih, balance]
      cases r <;> simp [Ray.turn] <;> omega
  have uni : Uniform (preload rays) := empty.run _
  refine ⟨uni, (uni.run rays).empty_iff.mpr ?_⟩
  rw [run_balance, preload, run_balance, neg, balance]
  omega

/-- The list before sorting by abscissa. The proof allows any permutation. -/
def charges (runs : List Run) (r : Run) (a b : Nat) : List Mark :=
  runs.flatMap fun low =>
    low.marks.filter fun (x, _) => a < x && x < b && visible runs low r x

theorem charges_balance {runs : List Run} {r : Run} {a b : Nat} {events : List Mark}
    (perm : events.Perm (charges runs r a b)) :
    balance (events.map Prod.snd) = visibleBalance runs r a b := by
  have same {xs ys : List Ray} (p : xs.Perm ys) : balance xs = balance ys := by
    induction p with
    | nil => rfl
    | cons _ _ ih => rw [balance, balance, ih]
    | swap => simp only [balance]; omega
    | trans _ _ ih jh => exact ih.trans jh
  rw [same (perm.map Prod.snd)]
  unfold charges visibleBalance
  suffices ∀ xs : List Run,
      balance ((xs.flatMap fun low =>
        low.marks.filter fun (x, _) => a < x && x < b && visible runs low r x).map Prod.snd) =
      (xs.map fun low =>
        balanceWhere (fun (x, _) => a < x && x < b && visible runs low r x) low.marks).sum from
    this runs
  intro xs
  induction xs with
  | nil => rfl
  | cons low xs ih =>
    rw [List.flatMap_cons, List.map_append, balance_append, ih, List.map_cons, List.sum_cons]
    rfl

/-- A reset discards all old reservations when the frame has no real
descendant. Only events strictly to the right of the slab remain. -/
def CanEmpty (runs : List Run) (r : Run) (a b : Nat) (events : List Mark) : Prop :=
  (events.map Prod.snd).foldl advance [] = [] ∨
  ∃ x, a ≤ x ∧ x < b ∧
    (¬ ∃ low ∈ runs, low.height < r.height ∧ low.left ≤ x ∧ x < low.right) ∧
    ∃ stack, Uniform stack ∧
      ((events.filter fun m => x < m.1).map Prod.snd).foldl advance stack = []

theorem canEmpty_iff {runs : List Run} {r : Run} {a b : Nat} {events : List Mark}
    (perm : events.Perm (charges runs r a b)) :
    CanEmpty runs r a b events ↔
      (constrained runs r a b = true → visibleBalance runs r a b = 0) := by
  have empty : Uniform [] := by simp [Uniform]
  have done := (empty.run (events.map Prod.snd)).empty_iff
  rw [run_balance, charges_balance perm, balance, Int.zero_add] at done
  constructor
  · rintro (ok | ⟨x, lo, hi, free, _⟩) covered
    · exact done.mp ok
    · exact (free ((constrained_iff ..).mp covered x lo hi)).elim
  · intro ok
    by_cases covered : constrained runs r a b = true
    · exact Or.inl (done.mpr (ok covered))
    · rw [constrained_iff] at covered
      obtain ⟨x, hx⟩ := Classical.not_forall.mp covered
      have lo := Classical.byContradiction fun h => hx fun le => False.elim (h le)
      have hi := Classical.byContradiction fun h => hx fun _ lt => False.elim (h lt)
      exact Or.inr ⟨x, lo, hi, fun has => hx fun _ _ => has, _, preload_spec _⟩

theorem canEmpty_of_check {runs : List Run} (checked : check runs = true)
    {r : Run} (hr : r ∈ runs) {a b : Nat} (gap : (a,b) ∈ r.segments)
    {events : List Mark} (perm : events.Perm (charges runs r a b)) :
    CanEmpty runs r a b events :=
  (canEmpty_iff perm).mpr (balance_of_check checked hr gap)

/-- The sweep can close every gap exactly when the balance test succeeds.
The order of enumeration is immaterial, so in particular the visible
markers can be processed by increasing abscissa. -/
theorem check_iff_reservations (runs : List Run) :
    check runs = true ↔
      simpleCenterline runs = true ∧ matchingRays runs = true ∧
      ∀ r ∈ runs, ∀ a b, (a, b) ∈ r.segments →
        ∀ events, events.Perm (charges runs r a b) → CanEmpty runs r a b events := by
  constructor
  · intro valid
    obtain ⟨⟨simple, matched⟩, _⟩ := (show (simpleCenterline runs = true ∧
      matchingRays runs = true) ∧ balancedSegments runs = true by
        simpa only [check, Bool.and_eq_true] using valid)
    exact ⟨simple, matched, fun _ hr _ _ gap _ perm => canEmpty_of_check valid hr gap perm⟩
  · rintro ⟨simple, matched, closes⟩
    unfold check
    rw [simple, matched, Bool.true_and, Bool.true_and]
    refine List.all_eq_true.mpr fun r hr => List.all_eq_true.mpr ?_
    rintro ⟨a,b⟩ gap
    by_cases covered : constrained runs r a b = true
    · have zero := (canEmpty_iff (List.Perm.refl (charges runs r a b))).mp
        (closes r hr a b gap _ (List.Perm.refl _)) covered
      simp [zero]
    · simp [covered]

end MapFolding.RayDiagram.Sweep
