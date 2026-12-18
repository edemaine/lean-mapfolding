import MapFolding.RayMatching
import Init.Data.List.Pairwise

/-! A positioned strip supplies the boundary balances and the zero balances
between successive matched markers required by the greedy edge check. -/

namespace MapFolding.RayMatching

abbrev Mark := Nat × Ray

/-- Net turn at the selected positions of a ray word. -/
def balanceWhere (p : Mark → Bool) (marks : List Mark) : Int :=
  balance ((marks.filter p).map Prod.snd)

def gapBalance (left right : Nat) (marks : List Mark) : Int :=
  balanceWhere (fun p => left < p.1 && p.1 < right) marks

/-- If there is no top marker, the sole gap is assigned to the left boundary. -/
def leading (top bottom : List Mark) : Int :=
  match top with
  | [] => balance (bottom.map Prod.snd)
  | t :: _ => balanceWhere (fun p => p.1 < t.1) bottom

def trailing (top bottom : List Mark) : Int :=
  match top.getLast? with
  | none => 0
  | some t => balanceWhere (fun p => t.1 < p.1) bottom

private theorem split_at_head {a : Mark} {top bottom : List Mark}
    (h : (a :: top).Sublist bottom) :
    ∃ before after, bottom = before ++ a :: after ∧ top.Sublist after := by
  induction bottom with
  | nil => simp at h
  | cons b bs ih =>
    rcases List.sublist_cons_iff.mp h with skip | ⟨rs, eq, take⟩
    · obtain ⟨before, after, rfl, matched⟩ := ih skip
      exact ⟨b :: before, after, rfl, matched⟩
    · obtain ⟨rfl, rfl⟩ := List.cons.inj eq
      exact ⟨[], bs, rfl, take⟩

private theorem separated_at_head {a : Mark} {before after : List Mark}
    (sorted : (before ++ a :: after).Pairwise (fun p q => p.1 < q.1)) :
    (∀ p ∈ before, p.1 < a.1) ∧ (∀ p ∈ after, a.1 < p.1) ∧
      after.Pairwise (fun p q => p.1 < q.1) := by
  have ⟨_, rest, across⟩ := List.pairwise_append.mp sorted
  exact ⟨fun p hp => across p hp a List.mem_cons_self,
    (List.pairwise_cons.mp rest).1, (List.pairwise_cons.mp rest).2⟩

private theorem filter_before {a : Mark} {before after : List Mark}
    (beforeLt : ∀ p ∈ before, p.1 < a.1) (afterGt : ∀ p ∈ after, a.1 < p.1) :
    (before ++ a :: after).filter (fun p => p.1 < a.1) = before := by
  rw [List.filter_append, List.filter_eq_self.mpr (fun p hp => by simp [beforeLt p hp])]
  have noTail : after.filter (fun p => p.1 < a.1) = [] :=
    List.filter_eq_nil_iff.mpr (fun p hp => by simp [Nat.not_lt_of_ge (Nat.le_of_lt (afterGt p hp))])
  simp [noTail]

private theorem filter_right {a : Mark} {before after : List Mark}
    (beforeLt : ∀ p ∈ before, p.1 < a.1) {left : Nat} (ha : a.1 ≤ left)
    (keep : Mark → Bool) :
    (before ++ a :: after).filter (fun p => left < p.1 && keep p) =
      after.filter (fun p => left < p.1 && keep p) := by
  rw [List.filter_append]
  have ex : before.filter (fun p => left < p.1 && keep p) = [] :=
    List.filter_eq_nil_iff.mpr (fun p hp => by
      simp [Nat.not_lt_of_ge (Nat.le_trans (Nat.le_of_lt (beforeLt p hp)) ha)])
  simp [ex, Nat.not_lt_of_ge ha]

private theorem gap_after {a b : Mark} {before after rest : List Mark}
    (beforeLt : ∀ p ∈ before, p.1 < a.1) (afterGt : ∀ p ∈ after, a.1 < p.1) :
    gapBalance a.1 b.1 (before ++ a :: after) = leading (b :: rest) after := by
  unfold gapBalance leading balanceWhere
  rw [filter_right beforeLt (Nat.le_refl a.1)]
  apply congrArg (fun xs : List Mark => balance (xs.map Prod.snd))
  exact List.filter_congr (fun p hp => by simp [afterGt p hp])

private theorem trailing_single {a : Mark} {before after : List Mark}
    (beforeLt : ∀ p ∈ before, p.1 < a.1) (afterGt : ∀ p ∈ after, a.1 < p.1) :
    trailing [a] (before ++ a :: after) = balance (after.map Prod.snd) := by
  have rightOnly := filter_right (after := after) beforeLt (Nat.le_refl a.1) (fun _ => true)
  have allAfter : after.filter (fun p => a.1 < p.1) = after :=
    List.filter_eq_self.mpr (fun p hp => decide_eq_true (afterGt p hp))
  have ex : (before ++ a :: after).filter (fun p => a.1 < p.1) = after := by
    simpa [allAfter] using rightOnly
  simp [trailing, balanceWhere, ex]

private theorem trailing_next {a b : Mark} {rest before after : List Mark}
    (beforeLt : ∀ p ∈ before, p.1 < a.1) (nextGt : ∀ p ∈ b :: rest, a.1 < p.1) :
    trailing (a :: b :: rest) (before ++ a :: after) = trailing (b :: rest) after := by
  have get : (a :: b :: rest).getLast? = (b :: rest).getLast? := by simp
  simp only [trailing, get]
  cases lastEq : (b :: rest).getLast? with
  | none => rfl
  | some z =>
    have hz := nextGt z (List.mem_of_getLast? lastEq)
    have rightOnly := filter_right (after := after) beforeLt (Nat.le_of_lt hz) (fun _ => true)
    simpa only [balanceWhere, Bool.and_true, rightOnly] using
      congrArg (fun xs : List Mark => balance (xs.map Prod.snd)) rightOnly

/-- The geometric matching and the balances in its internal gaps imply
the local validity test of §4.2.4. -/
theorem positioned_arrangable {top bottom : List Mark}
    (topOrder : top.Pairwise (fun p q => p.1 < q.1))
    (bottomOrder : bottom.Pairwise (fun p q => p.1 < q.1))
    (matched : top.Sublist bottom)
    (internal : ∀ pair ∈ top.zip top.tail, gapBalance pair.1.1 pair.2.1 bottom = 0) :
    Arrangable (leading top bottom) (trailing top bottom)
      (top.map Prod.snd) (bottom.map Prod.snd) := by
  induction top generalizing bottom with
  | nil => exact .done (by simp [leading, trailing])
  | cons a rest ih =>
    obtain ⟨before, after, rfl, tailMatch⟩ := split_at_head matched
    obtain ⟨beforeLt, afterGt, tailOrder⟩ := separated_at_head bottomOrder
    obtain ⟨nextGt, restOrder⟩ := List.pairwise_cons.mp topOrder
    have lead :
        leading (a :: rest) (before ++ a :: after) = balance (before.map Prod.snd) := by
      simp [leading, balanceWhere, filter_before beforeLt afterGt]
    rw [lead, List.map_append, List.map_cons, List.map_cons]
    apply Arrangable.matchRay rfl
    cases rest with
    | nil =>
      exact .done (by simp [trailing_single beforeLt afterGt])
    | cons b rest =>
      have leadRest : leading (b :: rest) after = 0 :=
        (gap_after (rest := rest) beforeLt afterGt).symm.trans (internal (a, b) List.mem_cons_self)
      rw [trailing_next beforeLt nextGt, ← leadRest]
      apply ih restOrder tailOrder tailMatch
      intro pair hp
      have original := internal pair (List.mem_cons_of_mem (a, b) hp)
      have leftGt := nextGt pair.1 (List.of_mem_zip hp).1
      simpa only [gapBalance, balanceWhere, filter_right beforeLt (Nat.le_of_lt leftGt) (fun p => p.1 < pair.2.1)] using original


/-- Boundary checks for positioned words. An empty top has only one gap,
whose balance equals the sum of the boundary contributions. -/
def BoundaryBalances (left right : Int) (top bottom : List Mark) : Prop :=
  if top.isEmpty then balance (bottom.map Prod.snd) = left + right
  else leading top bottom = left ∧ trailing top bottom = right

/-- Realize a successful local check over any increasing placement of the
bottom word. Every matched top ray inherits its bottom ray's position. -/
theorem Arrangable.positioned {left right : Int} {top bottom : List Ray}
    (h : Arrangable left right top bottom) (bottomMarks : List Mark)
    (projection : bottomMarks.map Prod.snd = bottom)
    (sorted : bottomMarks.Pairwise (fun p q => p.1 < q.1)) :
    ∃ topMarks, topMarks.map Prod.snd = top ∧ topMarks.Sublist bottomMarks ∧
      BoundaryBalances left right topMarks bottomMarks ∧
      ∀ pair ∈ topMarks.zip topMarks.tail, gapBalance pair.1.1 pair.2.1 bottomMarks = 0 := by
  induction h generalizing bottomMarks with
  | done h =>
    exact ⟨[], rfl, List.nil_sublist _, by simpa [BoundaryBalances, projection] using h, by simp⟩
  | @matchRay left right r top gap rest lead _ ih =>
    obtain ⟨before, tail, rfl, beforeProj, tailProj⟩ := List.map_eq_append_iff.mp projection
    obtain ⟨a, after, rfl, color, afterProj⟩ := List.map_eq_cons_iff.mp tailProj
    obtain ⟨beforeLt, afterGt, tailOrder⟩ := separated_at_head sorted
    obtain ⟨topMarks, topProj, sub, ends, gaps⟩ := ih after afterProj tailOrder
    refine ⟨a :: topMarks, by simp [color, topProj],
      List.sublist_append_of_sublist_right (.cons_cons a sub), ?_, ?_⟩
    · simp only [BoundaryBalances, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
      refine ⟨?_, ?_⟩
      · simpa [leading, balanceWhere, filter_before beforeLt afterGt, beforeProj] using lead
      · cases topMarks with
        | nil => simpa [BoundaryBalances, trailing_single beforeLt afterGt] using ends
        | cons b rest =>
          rw [trailing_next beforeLt (fun p hp => afterGt p (sub.subset hp))]
          exact ends.2
    · intro pair hp
      cases topMarks with
      | nil => simp at hp
      | cons b rest =>
        rcases List.mem_cons.mp hp with first | later
        · subst pair
          exact (gap_after (rest := rest) beforeLt afterGt).trans ends.1
        · have leftGt := afterGt pair.1 (sub.subset (List.of_mem_zip later).1)
          simpa only [gapBalance, balanceWhere,
            filter_right beforeLt (Nat.le_of_lt leftGt) (fun p => p.1 < pair.2.1)] using gaps pair later


/-- On any increasing placement of the bottom rays, the local checker is
equivalent to an aligned placement of the top rays with the stated balances. -/
theorem check_iff_positioned {left right : Int} {top : List Ray} {bottom : List Mark}
    (sorted : bottom.Pairwise (fun p q => p.1 < q.1)) :
    check left right top (bottom.map Prod.snd) = true ↔
      ∃ topMarks, topMarks.map Prod.snd = top ∧ topMarks.Sublist bottom ∧
        BoundaryBalances left right topMarks bottom ∧
        ∀ pair ∈ topMarks.zip topMarks.tail, gapBalance pair.1.1 pair.2.1 bottom = 0 := by
  rw [check_iff]
  constructor
  · intro h
    exact h.positioned bottom rfl sorted
  · rintro ⟨topMarks, rfl, h, ends, internal⟩
    cases topMarks with
    | nil => exact .done ends
    | cons a tail =>
      change leading (a :: tail) bottom = left ∧ trailing (a :: tail) bottom = right at ends
      rw [← ends.1, ← ends.2]
      exact positioned_arrangable (sorted.sublist h) sorted h internal

end MapFolding.RayMatching
