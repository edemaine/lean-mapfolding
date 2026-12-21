import Init.Data.List.Sublist
import Init.Omega

/-! The north/south matching problem for one edge of Morgan's hidden tree (§4.2.4). -/

namespace MapFolding.RayMatching

/-- The two ray types contribute opposite turns. -/
inductive Ray where
  | north | south
  deriving DecidableEq, Repr, BEq, ReflBEq, LawfulBEq

def Ray.turn : Ray → Int
  | .north => 1
  | .south => -1

def balance : List Ray → Int
  | [] => 0
  | r :: rs => r.turn + balance rs

theorem balance_append (xs ys : List Ray) :
    balance (xs ++ ys) = balance xs + balance ys := by
  induction xs with
  | nil => simp [balance]
  | cons x xs ih =>
    simp only [List.cons_append, balance, ih]
    omega

theorem balance_reverse (xs : List Ray) : balance xs.reverse = balance xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.reverse_cons, balance_append, balance, ih]
    omega

/-- Each top ray meets an equal bottom ray in left-to-right order. The first gap
has balance `left`, every internal gap has balance zero, and the last gap has
balance `right`. With no top rays the single gap has balance `left + right`. -/
inductive Arrangable : Int → Int → List Ray → List Ray → Prop where
  | done {left right : Int} {bottom : List Ray} :
      balance bottom = left + right → Arrangable left right [] bottom
  | matchRay {left right : Int} {r : Ray} {top gap rest : List Ray} :
      balance gap = left → Arrangable 0 right top rest →
      Arrangable left right (r :: top) (gap ++ r :: rest)

/-- Two strips concatenate when their contributions at the common boundary
are opposite. This also covers a strip with no top ray, whose whole bottom
word contributes to the merged gap. -/
theorem Arrangable.append {left cut right : Int} {top₁ bottom₁ top₂ bottom₂ : List Ray}
    (a : Arrangable left cut top₁ bottom₁) (b : Arrangable (-cut) right top₂ bottom₂) :
    Arrangable left right (top₁ ++ top₂) (bottom₁ ++ bottom₂) := by
  induction a with
  | done total₁ =>
    cases b with
    | done total₂ =>
      exact .done (by rw [balance_append, total₁, total₂]; omega)
    | matchRay lead rest =>
      simp only [List.nil_append, ← List.append_assoc]
      exact .matchRay (by rw [balance_append, total₁, lead]; omega) rest
  | matchRay lead _ ih =>
    simp only [List.cons_append, List.append_assoc]
    exact .matchRay lead (ih b)

/-- Mark each ray with the running north-minus-south count just before it. -/
def annotate (start : Int) : List Ray → List (Int × Ray)
  | [] => []
  | r :: rs => (start, r) :: annotate (start + r.turn) rs

private theorem annotate_append (start : Int) (xs ys : List Ray) :
    annotate start (xs ++ ys) = annotate start xs ++ annotate (start + balance xs) ys := by
  induction xs generalizing start with
  | nil => simp [annotate, balance]
  | cons r rs ih =>
    simp only [List.cons_append, annotate, balance, ih]
    rw [show start + r.turn + balance rs = start + (r.turn + balance rs) by omega]

private theorem sublist_of_arrangable {left right : Int} {top bottom : List Ray}
    (h : Arrangable left right top bottom) (start : Int) :
    (annotate (start + left) top).Sublist (annotate start bottom) := by
  induction h generalizing start with
  | done => exact List.nil_sublist _
  | @matchRay left right r top gap rest hgap _ ih =>
    rw [annotate_append, hgap]
    apply List.sublist_append_of_sublist_right
    simp only [annotate, List.cons_sublist_cons]
    simpa using ih (start + left + r.turn)

theorem Arrangable.total_balance {left right : Int} {top bottom : List Ray}
    (h : Arrangable left right top bottom) :
    balance bottom = left + balance top + right := by
  induction h with
  | done h => simpa [balance] using h
  | matchRay hgap _ ih =>
    simp only [balance_append, balance, hgap] at *
    omega

private theorem arrangable_of_sublist {left right : Int} {top bottom : List Ray}
    (start : Int) (h : (annotate (start + left) top).Sublist (annotate start bottom))
    (total : balance bottom = left + balance top + right) :
    Arrangable left right top bottom := by
  induction bottom generalizing top start left with
  | nil =>
    cases top with
    | nil => exact .done (by simpa [balance] using total)
    | cons r rs => simp [annotate] at h
  | cons b bs ih =>
    cases top with
    | nil => exact .done (by simpa [balance] using total)
    | cons r rs =>
      simp only [annotate] at h
      rcases List.sublist_cons_iff.mp h with skip | ⟨_, eq, take⟩
      · have hs : start + b.turn + (left - b.turn) = start + left := by omega
        have continued := ih (top := r :: rs) (left := left - b.turn) (start + b.turn)
          (by simpa only [hs, annotate] using skip) (by simp only [balance] at total ⊢; omega)
        cases continued with
        | @matchRay _ _ _ _ gap rest hgap hrest =>
          exact .matchRay (gap := b :: gap) (by simp only [balance]; omega) hrest
      · have heads := congrArg List.head? eq
        have tails := congrArg List.tail eq
        simp only [List.head?_cons, Option.some.injEq] at heads
        have hleft : left = 0 := by have := congrArg Prod.fst heads; omega
        have hr : r = b := congrArg Prod.snd heads
        subst left
        subst r
        refine .matchRay (gap := []) rfl (ih (left := 0) (start + b.turn) ?_ ?_)
        · simp only [List.tail_cons, Int.add_zero] at tails
          rw [Int.add_zero, tails]
          exact take
        · simp only [balance] at total
          omega

/-- A common initial ray word can be removed from an anchored match. -/
theorem Arrangable.cancel_common_prefix {before top bottom : List Ray}
    (h : Arrangable 0 0 (before ++ top) (before ++ bottom)) :
    Arrangable 0 0 top bottom := by
  have sub := sublist_of_arrangable h 0
  simp only [Int.add_zero, Int.zero_add, annotate_append] at sub
  have cancel {α : Type} (prefix₀ small large : List α)
      (fit : (prefix₀ ++ small).Sublist (prefix₀ ++ large)) : small.Sublist large := by
    induction prefix₀ with
    | nil => exact fit
    | cons a rest ih => exact ih (List.cons_sublist_cons.mp fit)
  apply arrangable_of_sublist (balance before)
  · simpa only [Int.add_zero] using cancel _ _ _ sub
  · have total := h.total_balance
    simp only [balance_append, Int.zero_add, Int.add_zero] at total ⊢
    omega

/-- Greedily match equal annotated rays, then check the total turn. Morgan's
left vertex stores the negative of the leading gap passed to this function. -/
def check (left right : Int) (top bottom : List Ray) : Bool :=
  (annotate left top).isSublist (annotate 0 bottom) &&
    decide (balance bottom = left + balance top + right)

theorem check_iff (left right : Int) (top bottom : List Ray) :
    check left right top bottom = true ↔ Arrangable left right top bottom := by
  simp only [check, Bool.and_eq_true, List.isSublist_iff_sublist, decide_eq_true_eq]
  constructor
  · rintro ⟨h, total⟩
    exact arrangable_of_sublist 0 (by simpa using h) total
  · intro h
    exact ⟨by simpa using sublist_of_arrangable h 0, h.total_balance⟩

/-- Reading an arranged strip in the other direction swaps its
boundary balances and preserves each internal gap balance. -/
theorem Arrangable.reverse {left right : Int} {top bottom : List Ray}
    (h : Arrangable left right top bottom) :
    Arrangable right left top.reverse bottom.reverse := by
  induction h with
  | done h => exact .done (by rw [balance_reverse, h, Int.add_comm])
  | @matchRay left right ray top gap rest lead _ reversed =>
    have piece : Arrangable 0 left [ray] (ray :: gap.reverse) :=
      .matchRay (gap := []) rfl (.done (by simp [balance_reverse, lead]))
    simpa only [List.reverse_cons, List.reverse_append, List.append_assoc, List.singleton_append,
      Int.neg_zero] using reversed.append (cut := 0) piece

/-- Cutting the top ray sequence after any prefix relaxes only the
trailing balance constraint. -/
theorem Arrangable.exists_trailing_balance_of_prefix {left right : Int} {part top bottom : List Ray}
    (arranged : Arrangable left right top bottom) (front : part <+: top) :
    ∃ v, Arrangable left v part bottom := by
  induction arranged generalizing part with
  | done total =>
    have empty : part = [] := by simpa using List.prefix_iff_eq_take.mp front
    subst part
    exact ⟨_, .done total⟩
  | @matchRay left right r top gap rest zero arranged ih =>
    cases part with
    | nil =>
      exact ⟨balance (gap ++ r :: rest) - left, .done (by omega)⟩
    | cons p more =>
      obtain ⟨after, eq⟩ := front
      obtain ⟨rfl, tails⟩ := List.cons.inj eq
      obtain ⟨v, fit⟩ := ih ⟨after, tails⟩
      exact ⟨v, .matchRay zero fit⟩

end MapFolding.RayMatching
