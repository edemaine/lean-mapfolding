import MapFolding.PositionedStrip

/-! State at an artificial cut inside an upper gap. Partial exposure must
survive later covered pieces until the gap ends at a ray or a station. -/

namespace MapFolding.RayMatching

/-- Coverage and signed turn count accumulated since the start of an upper gap. -/
structure GapState where
  covered : Bool
  net : Int
  deriving DecidableEq, Repr

namespace GapState

/-- A new gap has no contributions and has had no uncovered piece. -/
def initial : GapState := ⟨true, 0⟩

/-- A completed, fully covered gap is balanced. Exposure removes that requirement. -/
def valid (s : GapState) : Bool := !s.covered || s.net == 0

/-- Adding another piece to the current gap accumulates turn count and exposure. -/
def append (s piece : GapState) : GapState := ⟨s.covered && piece.covered, s.net + piece.net⟩

theorem append_assoc (a b c : GapState) : (a.append b).append c = a.append (b.append c) := by
  cases a; cases b; cases c
  simp [append, Bool.and_assoc, Int.add_assoc]

@[simp] theorem initial_append (s : GapState) : initial.append s = s := by
  cases s
  simp [initial, append]

end GapState

/-- A covered piece extends the same gap if there are no top markers.
Otherwise its first gap closes the incoming gap, its internal gaps are
balanced, and its final gap starts the outgoing state. -/
def FiniteTransition (before after : GapState) (top bottom : List Ray) : Prop :=
  match top with
  | [] => after = before.append ⟨true, balance bottom⟩
  | _ :: _ => after.covered = true ∧
    ∃ firstGap, (before.append ⟨true, firstGap⟩).valid = true ∧
      Arrangable firstGap after.net top bottom

/-- Compute the effective leading gap from the total balance. This works
even when the incoming part was exposed and imposes no balancing condition. -/
def checkFiniteTransition (before after : GapState) (top bottom : List Ray) : Bool :=
  match top with
  | [] => decide (after = before.append ⟨true, balance bottom⟩)
  | _ :: _ =>
    let firstGap := balance bottom - balance top - after.net
    after.covered && (before.append ⟨true, firstGap⟩).valid && check firstGap after.net top bottom

theorem checkFiniteTransition_iff (before after : GapState) (top bottom : List Ray) :
    checkFiniteTransition before after top bottom = true ↔ FiniteTransition before after top bottom := by
  cases top with
  | nil => simp [checkFiniteTransition, FiniteTransition]
  | cons a as =>
    simp only [checkFiniteTransition, FiniteTransition, Bool.and_eq_true, check_iff]
    constructor
    · rintro ⟨⟨covered, valid⟩, arranged⟩
      exact ⟨covered, _, valid, arranged⟩
    · rintro ⟨covered, d, valid, arranged⟩
      have total := arranged.total_balance
      have eq : balance bottom - balance (a :: as) - after.net = d := by omega
      rw [eq]
      exact ⟨⟨covered, valid⟩, arranged⟩

/-- A positive-width piece with lower contact at infinity contributes no
visible rays. It exposes the current gap, and top rays in the piece start
new exposed gaps. -/
def exposedTransition (before : GapState) (top : List Ray) : GapState :=
  if top.isEmpty then before.append ⟨false, 0⟩ else ⟨false, 0⟩

/-- The geometric data for a finite strip transition, with a common
horizontal position for each matched ray. An empty top extends the
incoming gap. A nonempty top closes the first gap, balances the internal
gaps, and starts the final gap. -/
def PositionedTransition (before after : GapState) (top bottom : List Mark) : Prop :=
  top.Sublist bottom ∧
    match top with
    | [] => after = before.append ⟨true, balance (bottom.map Prod.snd)⟩
    | _ :: _ => after.covered = true ∧
        (before.append ⟨true, leading top bottom⟩).valid = true ∧
        trailing top bottom = after.net ∧
        ∀ pair ∈ top.zip top.tail, gapBalance pair.1.1 pair.2.1 bottom = 0

/-- An accepted finite strip can be placed over any increasing
coordinates for its bottom rays. -/
theorem FiniteTransition.positioned {before after : GapState} {top bottom : List Ray}
    (transition : FiniteTransition before after top bottom) (bottomMarks : List Mark)
    (bottomWord : bottomMarks.map Prod.snd = bottom)
    (ordered : bottomMarks.Pairwise (fun p q => p.1 < q.1)) :
    ∃ topMarks, topMarks.map Prod.snd = top ∧ PositionedTransition before after topMarks bottomMarks := by
  cases top with
  | nil =>
    exact ⟨[], rfl, List.nil_sublist _, by simpa [bottomWord, FiniteTransition] using transition⟩
  | cons ray rest =>
    obtain ⟨covered, firstGap, valid, matchRays⟩ := transition
    obtain ⟨topMarks, topWord, subset, ends, balanced⟩ := matchRays.positioned bottomMarks bottomWord ordered
    cases topMarks with
    | nil => simp at topWord
    | cons m ms =>
      have boundary : leading (m :: ms) bottomMarks = firstGap ∧ trailing (m :: ms) bottomMarks = after.net := ends
      exact ⟨m :: ms, topWord, subset, covered, by rwa [boundary.1], boundary.2, balanced⟩

/-- A covered piece with no top marker composes by adding its bottom balance. -/
@[simp] theorem finiteTransition_noTop (before after : GapState) (bottom : List Ray) :
    FiniteTransition before after [] bottom ↔ after = before.append ⟨true, balance bottom⟩ :=
  Iff.rfl

/-- The gap state is sufficient to join two covered strip pieces.
The bottom words may come from different visible runs. -/
theorem FiniteTransition.append {before between after : GapState}
    {top₁ bottom₁ top₂ bottom₂ : List Ray}
    (first : FiniteTransition before between top₁ bottom₁)
    (second : FiniteTransition between after top₂ bottom₂) :
    FiniteTransition before after (top₁ ++ top₂) (bottom₁ ++ bottom₂) := by
  cases top₁ with
  | nil =>
    rw [finiteTransition_noTop] at first
    subst between
    cases top₂ with
    | nil =>
      simp only [List.nil_append, finiteTransition_noTop] at second ⊢
      simpa [GapState.append, balance_append, Int.add_assoc] using second
    | cons b bs =>
      obtain ⟨covered, lead, finished, arranged⟩ := second
      have leadingMatch : Arrangable (balance bottom₁ + lead) (-lead) [] bottom₁ := .done (by omega)
      have whole := leadingMatch.append (by simpa using arranged)
      exact ⟨covered, balance bottom₁ + lead,
        by simpa [GapState.append, Int.add_assoc] using finished, whole⟩
  | cons a as =>
    obtain ⟨covered, lead, finished, arranged⟩ := first
    cases top₂ with
    | nil =>
      rw [finiteTransition_noTop] at second
      subst after
      have suffix : Arrangable (-between.net) (between.net + balance bottom₂) [] bottom₂ := .done (by omega)
      have whole := arranged.append suffix
      simpa [GapState.append] using
        (show FiniteTransition before ⟨between.covered, between.net + balance bottom₂⟩
          ((a :: as) ++ []) (bottom₁ ++ bottom₂) from
            ⟨covered, lead, finished, whole⟩)
    | cons b bs =>
      obtain ⟨afterCovered, secondLead, closed, secondArranged⟩ := second
      have balanced : between.net + secondLead = 0 := by
        simpa [GapState.valid, GapState.append, covered] using closed
      have eq : secondLead = -between.net := by omega
      rw [eq] at secondArranged
      exact ⟨afterCovered, lead, finished, arranged.append secondArranged⟩

/-- A chain of covered strip pieces, started at a fresh gap and closed
at its end, has a balanced ray arrangement. -/
theorem FiniteTransition.arrangable_of_valid {after : GapState} {top bottom : List Ray}
    (transition : FiniteTransition GapState.initial after top bottom) (closed : after.valid = true) :
    Arrangable 0 0 top bottom := by
  cases top with
  | nil =>
    rw [finiteTransition_noTop, GapState.initial_append] at transition
    subst after
    exact .done (by simpa [GapState.valid] using closed)
  | cons a rest =>
    obtain ⟨covered, lead, finished, arranged⟩ := transition
    have leadZero : lead = 0 := by simpa [GapState.valid] using finished
    have trailZero : after.net = 0 := by simpa [GapState.valid, covered] using closed
    rwa [leadZero, trailZero] at arranged

/-- A run endpoint closes the final gap, so its outgoing state may be
anything that passes the completed-gap test. -/
def checkFiniteAtEnd (before : GapState) (top bottom : List Ray) : Bool :=
  match top with
  | [] => (before.append ⟨true, balance bottom⟩).valid
  | _ :: _ => checkFiniteTransition before ⟨true, 0⟩ top bottom

theorem checkFiniteAtEnd_iff (before : GapState) (top bottom : List Ray) :
    checkFiniteAtEnd before top bottom = true ↔
      ∃ after, FiniteTransition before after top bottom ∧ after.valid = true := by
  cases top with
  | nil =>
    simp only [checkFiniteAtEnd, FiniteTransition]
    exact ⟨fun h => ⟨_, rfl, h⟩, by rintro ⟨_, rfl, h⟩; exact h⟩
  | cons a as =>
    rw [checkFiniteAtEnd, checkFiniteTransition_iff]
    constructor
    · intro pass
      exact ⟨_, pass, rfl⟩
    · rintro ⟨after, pass, closed⟩
      have covered := pass.1
      have net : after.net = 0 := by
        simpa [GapState.valid, covered] using closed
      have eq : after = ⟨true, 0⟩ := by cases after; simp_all
      exact eq ▸ pass

/-- With covered boundaries the state test reduces to the original greedy
edge check, including the empty-top case. -/
theorem checkFiniteTransition_covered (left right : Int) (top bottom : List Ray) :
    checkFiniteTransition ⟨true, left⟩ ⟨true, right⟩ top bottom = true ↔
      check (-left) right top bottom = true := by
  rw [checkFiniteTransition_iff, check_iff]
  cases top with
  | nil =>
    simp only [FiniteTransition, GapState.append, Bool.and_true, GapState.mk.injEq, true_and]
    constructor
    · intro net
      exact .done (by omega)
    · intro h
      have := h.total_balance
      simp only [balance] at this
      omega
  | cons a as =>
    simp only [FiniteTransition, GapState.append, Bool.and_true, GapState.valid,
      Bool.not_true, Bool.false_or, beq_iff_eq, true_and]
    constructor
    · rintro ⟨d, net, arranged⟩
      have eq : d = -left := by omega
      simpa [eq] using arranged
    · intro h
      exact ⟨-left, by omega, h⟩

end MapFolding.RayMatching
