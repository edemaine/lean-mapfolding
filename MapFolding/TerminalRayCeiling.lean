import MapFolding.TerminalRayCeilingDecomposition

namespace MapFolding.ComponentAssembly

open GluingCandidate RayDiagram RayDiagram.Segment RayFaceAccounting
  StackAssembly TunnelInsertion
open TerminalRayCeilingInternal

section

variable {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
variable {order : WordDrawingOrder x height} {injective : Function.Injective height}
variable {first : Bool} {g : Gap word} {m : Nat}


private noncomputable def contactRootGap (order : WordDrawingOrder x height)
    (injective : Function.Injective height) {g : Gap word}
    (A : CeilingContact (gapSegment order injective g)) : Gap word :=
  Classical.choose ((gapSegment_bijective order injective).2 A.val.val.ofBelowHeight)

private theorem gapSegment_contactRootGap (order : WordDrawingOrder x height)
    (injective : Function.Injective height) {g : Gap word}
    (A : CeilingContact (gapSegment order injective g)) :
    gapSegment order injective (contactRootGap order injective A) = A.val.val.ofBelowHeight :=
  Classical.choose_spec ((gapSegment_bijective order injective).2 A.val.val.ofBelowHeight)

/-- The local attaching condition for a ceiling when its children's
orders may enclose their roots. -/
def CeilingAttachingTurnsCompatible (order : WordDrawingOrder x height)
    (injective : Function.Injective height) (g : Gap word) : Prop :=
  AttachingPortsCompatible order injective g (strictLowerColumns order injective g)
    (fun A : CeilingContact (gapSegment order injective g) => A.val.val.ofBelowHeight) (contactRootGap order injective)

/-- An enclosure choice at one level is supported either by the
usual attachment conditions or by two disjoint ceilings over a base. -/
def LocalCeilingChoice (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (anchor : Gap word → Gap word) (g : Gap word) : Prop :=
  (anchor g = g ∧ AttachingPortsCompatible order injective g (strictLowerColumns order injective g)
    (fun A : CeilingContact (gapSegment order injective g) => A.val.val.ofBelowHeight)
    (fun A => anchor (contactRootGap order injective A))) ∨
  ∃ base, CeilingsWithCommonBase order injective g (anchor g) base (anchor base)

/-- Assemble the ordinary ceiling constructors from certified choices on
all lower contacts. -/
theorem CeilingDecomposition.of_attaching_contacts
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true)
    (enclosing : CeilingContact (gapSegment order injective g) → Gap word)
    (atRoof : AttachingPortsCompatible order injective g (strictLowerColumns order injective g)
      (fun A => A.val.val.ofBelowHeight) enclosing)
    (children : ∀ (A : CeilingContact (gapSegment order injective g)) (q : Gap word),
      gapSegment order injective q = A.val.val.ofBelowHeight →
      CeilingDecomposition order injective q (enclosing A)) :
    CeilingDecomposition order injective g g := by
  classical
  let seg := gapSegment order injective
  by_cases turns : ∀ j : Fin word.length, (seg j.castSucc).Within (seg g) →
    (seg j.succ).Within (seg g) → (word.get j).switchWalls = false
  · exact .turns turns
  by_cases covered : GapCovered x height g
  · obtain ⟨m, ⟨chain⟩⟩ := exists_covered_ceiling_chain order injective stations checked covered
    have same : chain.lowerColumns = strictLowerColumns order injective g :=
      Finset.ext fun _ => (chain.mem_lowerColumns_iff_within checked).trans mem_strictLowerColumns.symm
    refine .ceiling chain (fun t => enclosing (chain.component t)) ?_
      (fun t => children (chain.component t))
    intro j incident
    have root : IncidentCut (strictLowerColumns order injective g) g j := same ▸ incident
    rcases atRoof root with edge | ⟨A, tag, atRoot⟩ | ⟨A, own, unused, sides⟩
    · exact Or.inl edge
    · obtain ⟨t, rfl⟩ := chain.component.surjective A
      exact Or.inr (Or.inl ⟨t, tag, atRoot⟩)
    · obtain ⟨t, rfl⟩ := chain.component.surjective A
      exact Or.inr (Or.inr ⟨t, own, unused, same.symm ▸ sides⟩)
  · have contact : Nonempty (CeilingContact (seg g)) := by
      have pair : ∃ j : Fin word.length, (seg j.castSucc).Within (seg g) ∧ (seg j.succ).Within (seg g) := by
        by_contra none
        exact turns (fun j left right => (none ⟨j, left, right⟩).elim)
      obtain ⟨j, before, after⟩ := pair
      have strict {p : Gap word} (ne : p ≠ g) (own : (seg p).Within (seg g)) :
          p ∈ strictLowerColumns order injective g :=
        mem_strictLowerColumns.mpr ⟨lt_of_le_of_ne own.height_le
          (fun h => ne (gapSegment_injective order injective (own.eq_of_height_eq checked h))), own⟩
      by_cases same : j.castSucc = g
      · have diff : j.succ ≠ g := fun eq => (Fin.castSucc_lt_succ (i := j)).ne (same.trans eq.symm)
        obtain ⟨A, _⟩ := exists_contact_of_mem_strictLowerColumns checked (strict diff after)
        exact ⟨A⟩
      · obtain ⟨A, _⟩ := exists_contact_of_mem_strictLowerColumns checked (strict same before)
        exact ⟨A⟩
    exact .separated covered contact enclosing atRoof children

/-- Local enclosure choices at all sublevels give a recursive
decomposition with those enclosing tunnels. -/
theorem CeilingDecomposition.of_local_choices
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true) (anchor : Gap word → Gap word)
    (fits : ∀ p : Gap word, (gapSegment order injective p).Within (gapSegment order injective g) →
      LocalCeilingChoice order injective anchor p) :
    CeilingDecomposition order injective g (anchor g) := by
  classical
  induction g using (measure fun p : Gap word => (gapSegment order injective p).height).wf.induction with
  | h g ih =>
    let seg := gapSegment order injective
    rcases fits g (Within.refl _) with ⟨atG, atRoof⟩ | ⟨base, pair⟩
    swap
    · apply CeilingDecomposition.pair pair
      have low : (seg base).height < (seg g).height := by
        simpa only [seg, Segment.height, gapSegment_height] using
          (pair.lowerBase base (Within.refl _)).trans pair.lowerCeiling
      have pm : base ∈ sublevelColumns (order := order) (injective := injective) (seg base) :=
        mem_sublevelColumns.mpr (Within.refl _)
      have own : (seg base).Within (seg g) :=
        mem_sublevelColumns.mp (pair.columns ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem pm))
      exact ih base low (fun p inside => fits p (inside.trans own))
    rw [atG]
    have children (A : CeilingContact (seg g)) (q : Gap word)
        (eq : seg q = A.val.val.ofBelowHeight) :
        CeilingDecomposition order injective q (anchor (contactRootGap order injective A)) := by
      have eqQ : contactRootGap order injective A = q :=
        gapSegment_injective order injective ((gapSegment_contactRootGap order injective A).trans eq.symm)
      rw [eqQ]
      have less : (seg q).height < (seg g).height := by
        rw [eq]
        exact (mem_belowHeight.mp A.val.val.runMem).2
      apply ih q less
      intro p own
      change (seg p).Within (seg q) at own
      exact fits p ((eq ▸ own).trans (contact_within_ceiling checked A))
    exact .of_attaching_contacts stations checked _ atRoof children

/-- An interior turn forces an enclosure at its port if the child
cannot accept the turn on an unused page. -/
def ForcesCeilingEnclosure (order : WordDrawingOrder x height)
    (injective : Function.Injective height) (g : Gap word)
    (A : CeilingContact (gapSegment order injective g)) (j : Fin word.length) : Prop :=
  IncidentCut (strictLowerColumns order injective g) g j ∧
    (gapSegment order injective (portColumn g j)).Within A.val.val.ofBelowHeight ∧
    x (markerPoint j) ≠ (gapSegment order injective g).spanLeft ∧
    x (markerPoint j) ≠ (gapSegment order injective g).spanRight ∧
    ¬ (¬ UsesPage (sublevelColumns (order := order) (injective := injective)
      A.val.val.ofBelowHeight) (j.val % 2) ∧
      AttachingTurnFits (x := x) (height := height) (strictLowerColumns order injective g) g j)

/-- A choice of enclosure for each child gives an ordinary ceiling
decomposition if each choice meets every forced port of that child. -/
theorem CeilingDecomposition.of_forced_enclosures
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true)
    (choices : ∀ A : CeilingContact (gapSegment order injective g), ∃ a,
      (∀ q : Gap word, gapSegment order injective q = A.val.val.ofBelowHeight →
        CeilingDecomposition order injective q a) ∧
      ∀ j, ForcesCeilingEnclosure order injective g A j → a = portColumn g j) :
    CeilingDecomposition order injective g g := by
  classical
  choose enclosing evidence ports using choices
  apply CeilingDecomposition.of_attaching_contacts stations checked enclosing ?_ evidence
  intro j incident
  by_cases edge : x (markerPoint j) = (gapSegment order injective g).spanLeft ∨
      x (markerPoint j) = (gapSegment order injective g).spanRight
  · exact Or.inl edge
  obtain ⟨A, owns⟩ := exists_contact_of_mem_strictLowerColumns checked (port_mem incident)
  by_cases unused : ¬ UsesPage (sublevelColumns (order := order) (injective := injective)
      A.val.val.ofBelowHeight) (j.val % 2) ∧
      AttachingTurnFits (x := x) (height := height) (strictLowerColumns order injective g) g j
  · exact Or.inr (Or.inr ⟨A, owns, unused.1, unused.2⟩)
  · have force : ForcesCeilingEnclosure order injective g A j :=
      ⟨incident, owns, fun eq => edge (Or.inl eq), fun eq => edge (Or.inr eq), unused⟩
    exact Or.inr (Or.inl ⟨A, ports A j force, owns⟩)

/-- A minimal sublevel with no assembly retains a ray. Neither the
single-base nor the paired-ceiling construction can use any certified
base enclosure. For the ordinary constructors, some child has
incompatible forced ports or cannot enclose a forced port. -/
def LowestCeilingObstruction (order : WordDrawingOrder x height)
    (injective : Function.Injective height) (g : Gap word) : Prop :=
  let seg := gapSegment order injective
  ∃ p : Gap word, (seg p).Within (seg g) ∧ (∀ a, ¬ CeilingDecomposition order injective p a) ∧
    (∀ q : Gap word, (seg q).Within (seg p) → (seg q).height < (seg p).height →
      ∃ a, CeilingDecomposition order injective q a) ∧
    (∃ j : Fin word.length, (seg j.castSucc).Within (seg p) ∧ (seg j.succ).Within (seg p) ∧
      (word.get j).switchWalls = true) ∧
    (∀ b a, CeilingDecomposition order injective b a →
      (CeilingsOverSingleBase order injective p b a →
        ∃ (j : Fin word.length) (r : Gap word),
          ¬ RetainedCut (sublevelColumns (order := order) (injective := injective) (seg b)) j ∧
          GapIncident r j ∧ (seg r).Within (seg b) ∧
          UsesPage (sublevelColumns (order := order) (injective := injective) (seg b)) (j.val % 2) ∧
          x (markerPoint j) ≠ (seg b).spanLeft ∧ x (markerPoint j) ≠ (seg b).spanRight ∧ a ≠ r) ∧
      ∀ c, ¬ CeilingsWithCommonBase order injective p c b a) ∧
    ∃ (A : CeilingContact (seg p)) (q : Gap word) (j : Fin word.length),
      seg q = A.val.val.ofBelowHeight ∧ ForcesCeilingEnclosure order injective p A j ∧
      ((∃ k, ForcesCeilingEnclosure order injective p A k ∧ portColumn p j ≠ portColumn p k) ∨
        ¬ CeilingDecomposition order injective q (portColumn p j))

/-- Locate the first obstruction from the bottom, where every strict
sublevel already has a certified enclosure. -/
theorem exists_lowest_ceiling_obstruction
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true)
    (missing : ∀ a, ¬ CeilingDecomposition order injective g a) :
    LowestCeilingObstruction order injective g := by
  classical
  let seg := gapSegment order injective
  let bad := Finset.univ.filter fun p : Gap word =>
    (seg p).Within (seg g) ∧ ∀ a, ¬ CeilingDecomposition order injective p a
  have memBad {p : Gap word} : p ∈ bad ↔
      (seg p).Within (seg g) ∧ ∀ a, ¬ CeilingDecomposition order injective p a := by
    simp [bad]
  obtain ⟨p, pm, minHeight⟩ := Finset.exists_min_image bad (fun p => (seg p).height)
    ⟨g, memBad.mpr ⟨Within.refl _, missing⟩⟩
  obtain ⟨within, noShape⟩ := memBad.mp pm
  have below (q : Gap word) (under : (seg q).Within (seg p)) (lt : (seg q).height < (seg p).height) :
      ∃ a, CeilingDecomposition order injective q a := by
    by_contra! none
    exact (not_lt_of_ge (minHeight q (memBad.mpr ⟨under.trans within, none⟩))) lt
  refine ⟨p, within, noShape, below, ?_, ?_, ?_⟩
  · by_contra! noRay
    apply noShape p
    exact .turns fun j left right => Bool.eq_false_iff.mpr (noRay j left right)
  · intro b a base
    refine ⟨?_, fun c pair => noShape c (.pair pair base)⟩
    intro shape
    by_contra! allPorts
    apply noShape p (.singleBase shape ?_ base)
    intro j r leaves inc own used
    by_cases edge : x (markerPoint j) = (seg b).spanLeft ∨ x (markerPoint j) = (seg b).spanRight
    · exact Or.inl edge
    exact Or.inr (allPorts j r leaves inc own used (fun eq => edge (Or.inl eq)) (fun eq => edge (Or.inr eq)))
  · have obstruction : ∃ A : CeilingContact (seg p), ∀ a,
        (∀ q : Gap word, seg q = A.val.val.ofBelowHeight → CeilingDecomposition order injective q a) →
          ∃ j, ForcesCeilingEnclosure order injective p A j ∧ a ≠ portColumn p j := by
      by_contra! choices
      exact noShape p (.of_forced_enclosures stations checked choices)
    obtain ⟨A, blocked⟩ := obstruction
    let q := contactRootGap order injective A
    have root : seg q = A.val.val.ofBelowHeight := gapSegment_contactRootGap order injective A
    have low : (seg q).height < (seg p).height := by
      rw [root]
      exact (mem_belowHeight.mp A.val.val.runMem).2
    obtain ⟨a, shape⟩ := below q (root.symm ▸ contact_within_ceiling checked A) low
    have atChild {a : Gap word} (shape : CeilingDecomposition order injective q a)
        (r : Gap word) (eq : seg r = A.val.val.ofBelowHeight) : CeilingDecomposition order injective r a := by
      rwa [gapSegment_injective order injective (eq.trans root.symm)]
    obtain ⟨j, forced, _⟩ := blocked a (atChild shape)
    refine ⟨A, q, j, root, forced, ?_⟩
    by_cases atPort : CeilingDecomposition order injective q (portColumn p j)
    · exact Or.inl (blocked _ (atChild atPort))
    · exact Or.inr atPort

/-- A component has a recursive assembly whenever each of its
sublevels has compatible attaching turns using their geometric roots. -/
theorem CeilingDecomposition.of_compatible_attaching_turns
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true)
    (fits : ∀ p : Gap word, (gapSegment order injective p).Within (gapSegment order injective g) →
      CeilingAttachingTurnsCompatible order injective p) :
    CeilingDecomposition order injective g g :=
  .of_local_choices stations checked id (fun p own => Or.inl ⟨rfl, fits p own⟩)

/-- A location where the recursive ceiling construction needs a
different wall placement. The turn is interior, attaches below the
child's root, and cannot use the unused-page criterion there. -/
def HasIncompatibleInteriorAttachment (order : WordDrawingOrder x height)
    (injective : Function.Injective height) (g : Gap word) : Prop :=
  ∃ (p : Gap word) (j : Fin word.length) (A : CeilingContact (gapSegment order injective p)),
    (gapSegment order injective p).Within (gapSegment order injective g) ∧
    IncidentCut (strictLowerColumns order injective p) p j ∧
    x (markerPoint j) ≠ (gapSegment order injective p).spanLeft ∧
    x (markerPoint j) ≠ (gapSegment order injective p).spanRight ∧
    (gapSegment order injective (portColumn p j)).Within A.val.val.ofBelowHeight ∧
    gapSegment order injective (portColumn p j) ≠ A.val.val.ofBelowHeight ∧
    (UsesPage (sublevelColumns (order := order) (injective := injective) A.val.val.ofBelowHeight) (j.val % 2) ∨
      ¬ AttachingTurnFits (x := x) (height := height) (strictLowerColumns order injective p) p j)

/-- Failure of the recursive certificates supplies an interior
attachment requiring a new placement at some sublevel. -/
theorem exists_incompatible_interior_attachment
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true)
    (missing : ¬ CeilingDecomposition order injective g g) :
    HasIncompatibleInteriorAttachment order injective g := by
  classical
  by_contra none
  apply missing
  refine CeilingDecomposition.of_compatible_attaching_turns stations checked ?_
  intro p own j turn
  let seg := gapSegment order injective
  by_cases edge : x (markerPoint j) = (seg p).spanLeft ∨ x (markerPoint j) = (seg p).spanRight
  · exact Or.inl edge
  obtain ⟨A, owns⟩ := exists_contact_of_mem_strictLowerColumns checked (port_mem turn)
  by_cases atRoot : seg (portColumn p j) = A.val.val.ofBelowHeight
  · exact Or.inr (Or.inl ⟨A, gapSegment_injective order injective
      ((gapSegment_contactRootGap order injective A).trans atRoot.symm), owns⟩)
  have works : ¬ UsesPage (sublevelColumns (order := order) (injective := injective)
      A.val.val.ofBelowHeight) (j.val % 2) ∧
      AttachingTurnFits (x := x) (height := height) (strictLowerColumns order injective p) p j := by
    constructor
    · intro used
      exact none ⟨p, j, A, own, turn, fun eq => edge (Or.inl eq), fun eq => edge (Or.inr eq),
        owns, atRoot, Or.inl used⟩
    · by_contra unfit
      exact none ⟨p, j, A, own, turn, fun eq => edge (Or.inl eq), fun eq => edge (Or.inr eq),
        owns, atRoot, Or.inr unfit⟩
  exact Or.inr (Or.inr ⟨A, owns, works⟩)

end

/-- A nonempty separator block has a unique highest gap, namely
the geometric root of the common overlap component. -/
private theorem Blocks.exists_highest_gap_of_nonempty
    {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
    {order : WordDrawingOrder x height} {injective : Function.Injective height} {first : Bool}
    (blocks : Blocks first x) {i : Fin (blocks.boundaries + 1)}
    (checked : check (drawWord x height) = true)
    (top : ∀ a b : Gap word, blocks.index a = blocks.index b ↔
      topComponent checked (gapSegment order injective a) = topComponent checked (gapSegment order injective b))
    (nonempty : (blocks.columns i).Nonempty) :
    ∃ g ∈ blocks.columns i, ∀ {p}, p ∈ blocks.columns i → p ≠ g →
      height (gapRun word p) < height (gapRun word g) := by
  obtain ⟨p, pm⟩ := nonempty
  let seg := gapSegment order injective
  let root := topComponent checked (seg p)
  obtain ⟨g, atRoot⟩ := (gapSegment_bijective order injective).2 root.val
  have rootEq : topComponent checked (seg g) = root :=
    topComponent_eq_of_within checked (b := root) (atRoot.symm ▸ Within.refl root.val)
  have gm : g ∈ blocks.columns i :=
    blocks.mem_columns.mpr ((blocks.mem_columns.mp pm).trans ((top p g).mpr rootEq.symm))
  refine ⟨g, gm, ?_⟩
  intro q qm ne
  have same := (top q g).mp ((blocks.mem_columns.mp qm).symm.trans (blocks.mem_columns.mp gm))
  have under := within_topComponent checked (seg q)
  change (seg q).Within (topComponent checked (seg q)).val at under
  rw [same, rootEq, ← atRoot] at under
  have low := lt_of_le_of_ne under.height_le
    (fun eq => ne (gapSegment_injective order injective (under.eq_of_height_eq checked eq)))
  simpa only [seg, Segment.height, gapSegment_height] using low

/-- The components still needed for the joint induction after handling
turn-only components, marked endpoint gaps and uncovered nonterminal gaps. -/
def RemainingOrdersWithSpanSides (word : List Junction) : Prop :=
  ∀ (first : Bool) (x : WordPoint word → Nat) (height : RunIndex word → Nat)
    (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (_stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true) (blocks : Blocks first x),
    (∀ a b : Gap word, blocks.index a = blocks.index b ↔
      topComponent checked (gapSegment order injective a) = topComponent checked (gapSegment order injective b)) →
    ∀ (i : Fin (blocks.boundaries + 1)) (g : Gap word),
      g ∈ blocks.columns i →
      (∀ {p}, p ∈ blocks.columns i → p ≠ g → height (gapRun word p) < height (gapRun word g)) →
      ¬ blocks.InternalTurns i →
      blocks.NoCeilingAssemblyCertificate i order injective _stations checked →
      (¬ CeilingDecomposition order injective g g) →
      HasIncompatibleInteriorAttachment order injective g →
      ¬ Nonempty (CoveredLaterGapOnMaximalFinalRun order injective g) →
      (∀ pre r keep m, drawWord x height = pre ++ [r] → r.marks = keep ++ [m] → g ≠ Fin.last _) →
      (∀ head tail, drawWord x height = head :: tail → head.marks ≠ [] → g ≠ 0) →
      (g = Fin.last word.length → ¬ Nonempty (UncoveredFinalTurnWithEndpointSpan order injective)) →
      (g = Fin.last word.length → ¬ Nonempty (FinalTurnAfterRay order injective)) →
      (g = Fin.last word.length →
        ¬ ∃ shape : FinalTurnWithExposedChildPhase order injective, shape.PortsCompatible blocks i) →
      (g = Fin.last word.length → ¬ Nonempty (CoveredFinalTurnWithOneChild order injective)) →
      (g = Fin.last word.length →
        ¬ ∃ shape : CoveredFinalTurnWithExposedChild order injective, shape.PortsCompatible blocks) →
      (g = 0 → ¬ UncoveredInitialGapWithEndpointSpan order injective) →
      (g = 0 → ¬ CoveredInitialTurnWithOneChild order injective) →
      (g = 0 → ¬ ∃ shape : CoveredInitialTurnWithExposedChild order injective, shape.PortsCompatible blocks) →
      (g = 0 → ¬ Nonempty (UncoveredInitialTurnAtChildRoot order injective)) →
      (¬ GapCovered x height g → g = 0 ∨ g = Fin.last word.length) →
      (∀ w : List Junction, w.length < word.length → CheckedComponentOrders w) →
      (∀ w : List Junction, w.length < word.length → CheckedSpanSides w) →
      blocks.HasCheckedComponentOrder order injective i

/-- Induct on word length with both the component order and the
geometric span parity available for shorter checked words. -/
theorem checkedComponentOrders_and_spanSides_of_remaining
    (orders : ∀ w, RemainingOrdersWithSpanSides w)
    (spans : ∀ w, RemainingSpanSides w) (word : List Junction) :
    CheckedComponentOrders word ∧ CheckedSpanSides word := by
  induction word using (measure (fun w : List Junction => w.length)).wf.induction with
  | h word ih =>
    have smaller : ∀ w : List Junction, w.length < word.length → CheckedComponentOrders w :=
      fun w len => (ih w len).1
    have smallerParity : ∀ w : List Junction, w.length < word.length → CheckedSpanSides w :=
      fun w len => (ih w len).2
    refine ⟨?_,checkedSpanSides_of_remaining_step (spans word) smallerParity⟩
    intro first x height order injective stations checked blocks top i
    apply blocks.hasCheckedComponentOrder_of_ceiling_cases i order injective stations checked top smaller
    intro turns noCertificate
    by_cases empty : ¬ (blocks.columns i).Nonempty
    · exact blocks.hasCheckedComponentOrder_of_no_retained_cuts order injective stations checked top
        (fun _ kept => empty ⟨_,kept.1⟩)
    obtain ⟨g, gm, highest⟩ := blocks.exists_highest_gap_of_nonempty checked top (not_not.mp empty)
    by_cases recursive : CeilingDecomposition order injective g g
    · exact recursive.assemble stations checked top gm (@highest)
    have incompatible := exists_incompatible_interior_attachment stations checked recursive
    by_cases coveredLater : Nonempty (CoveredLaterGapOnMaximalFinalRun order injective g)
    · obtain ⟨shape⟩ := coveredLater
      exact shape.assemble stations checked top gm smaller
    by_cases final : ∃ pre r keep m, drawWord x height = pre ++ [r] ∧ r.marks = keep ++ [m] ∧
        g = Fin.last word.length
    · obtain ⟨pre,r,keep,m,drawn,marks,rfl⟩ := final
      exact blocks.hasCheckedComponentOrder_of_marked_final_gap stations checked top drawn marks gm
        (@highest) smaller smallerParity
    have notMarked pre r keep m (drawn : drawWord x height = pre ++ [r]) (marks : r.marks = keep ++ [m])
        (eq : g = Fin.last word.length) : False := final ⟨pre,r,keep,m,drawn,marks,eq⟩
    by_cases initial : ∃ head tail, drawWord x height = head :: tail ∧ head.marks ≠ [] ∧ g = 0
    · obtain ⟨head,tail,drawn,marked,rfl⟩ := initial
      exact blocks.hasCheckedComponentOrder_of_marked_initial_gap checked top drawn marked gm
        (@highest) smaller smallerParity
    have notInitial head tail (drawn : drawWord x height = head :: tail) (marked : head.marks ≠ [])
        (eq : g = 0) : False := initial ⟨head,tail,drawn,marked,eq⟩
    by_cases anchoredFinal : g = Fin.last word.length ∧ Nonempty (FinalTurnAfterRay order injective)
    · obtain ⟨rfl,⟨shape⟩⟩ := anchoredFinal
      exact shape.assemble stations checked top gm (@highest) smaller smallerParity
    have notAnchoredFinal (atEnd : g = Fin.last word.length)
        (shape : Nonempty (FinalTurnAfterRay order injective)) : False :=
      anchoredFinal ⟨atEnd,shape⟩
    by_cases certifiedFinal : g = Fin.last word.length ∧
        ∃ shape : FinalTurnWithExposedChildPhase order injective, shape.PortsCompatible blocks i
    · obtain ⟨rfl,shape,compatible⟩ := certifiedFinal
      exact shape.assemble stations checked top gm (@highest) compatible smaller
    have notCertifiedFinal (atEnd : g = Fin.last word.length)
        (shape : ∃ shape : FinalTurnWithExposedChildPhase order injective, shape.PortsCompatible blocks i) :
        False := certifiedFinal ⟨atEnd,shape⟩
    by_cases unmarkedFinal : g = Fin.last word.length ∧ Nonempty (UncoveredFinalTurnWithEndpointSpan order injective)
    · obtain ⟨rfl,⟨shape⟩⟩ := unmarkedFinal
      exact shape.assemble stations checked top gm (@highest) smaller smallerParity
    have notUnmarkedFinal (atEnd : g = Fin.last word.length)
        (shape : Nonempty (UncoveredFinalTurnWithEndpointSpan order injective)) : False :=
      unmarkedFinal ⟨atEnd,shape⟩
    by_cases coveredFinal : g = Fin.last word.length ∧ Nonempty (CoveredFinalTurnWithOneChild order injective)
    · obtain ⟨rfl,⟨shape⟩⟩ := coveredFinal
      exact shape.assemble stations checked top gm (@highest) smaller smallerParity
    have notCoveredFinal (atEnd : g = Fin.last word.length)
        (shape : Nonempty (CoveredFinalTurnWithOneChild order injective)) : False :=
      coveredFinal ⟨atEnd,shape⟩
    by_cases coveredPort : g = Fin.last word.length ∧
        ∃ shape : CoveredFinalTurnWithExposedChild order injective, shape.PortsCompatible blocks
    · obtain ⟨rfl,shape,compatible⟩ := coveredPort
      exact shape.assemble stations checked top gm (@highest) compatible smaller
    have notCoveredPort (atEnd : g = Fin.last word.length)
        (shape : ∃ shape : CoveredFinalTurnWithExposedChild order injective, shape.PortsCompatible blocks) : False :=
      coveredPort ⟨atEnd,shape⟩
    by_cases alignedInitial : g = 0 ∧ UncoveredInitialGapWithEndpointSpan order injective
    · obtain ⟨rfl,shape⟩ := alignedInitial
      exact shape.assemble checked top gm (@highest) smaller smallerParity
    have notAlignedInitial (atStart : g = 0) (shape : UncoveredInitialGapWithEndpointSpan order injective) :
        False := alignedInitial ⟨atStart,shape⟩
    by_cases coveredInitial : g = 0 ∧ CoveredInitialTurnWithOneChild order injective
    · obtain ⟨rfl,shape⟩ := coveredInitial
      exact shape.assemble checked top gm (@highest) smaller smallerParity
    have notCoveredInitial (atStart : g = 0) (shape : CoveredInitialTurnWithOneChild order injective) : False :=
      coveredInitial ⟨atStart,shape⟩
    by_cases coveredInitialPort : g = 0 ∧
        ∃ shape : CoveredInitialTurnWithExposedChild order injective, shape.PortsCompatible blocks
    · obtain ⟨rfl,shape,fits⟩ := coveredInitialPort
      exact shape.assemble checked top gm (@highest) fits smaller smallerParity
    have notCoveredInitialPort (atStart : g = 0)
        (shape : ∃ shape : CoveredInitialTurnWithExposedChild order injective, shape.PortsCompatible blocks) : False :=
      coveredInitialPort ⟨atStart,shape⟩
    by_cases anchoredInitial : g = 0 ∧ Nonempty (UncoveredInitialTurnAtChildRoot order injective)
    · obtain ⟨rfl,⟨shape⟩⟩ := anchoredInitial
      exact shape.assemble checked top gm (@highest) smaller smallerParity
    have notAnchoredInitial (atStart : g = 0) (shape : Nonempty (UncoveredInitialTurnAtChildRoot order injective)) :
        False := anchoredInitial ⟨atStart,shape⟩
    by_cases endGap : g = 0 ∨ g = Fin.last word.length
    swap
    · by_cases covered : GapCovered x height g
      · exact orders word first x height order injective stations checked blocks top i g gm (@highest)
          turns noCertificate recursive incompatible coveredLater notMarked notInitial notUnmarkedFinal notAnchoredFinal notCertifiedFinal notCoveredFinal notCoveredPort notAlignedInitial notCoveredInitial notCoveredInitialPort notAnchoredInitial (fun h => (h covered).elim) smaller smallerParity
      · have inside : 0 < g.val ∧ g.val < word.length := by
          have lo : g.val ≠ 0 := fun eq => endGap (Or.inl (Fin.ext eq))
          have hi : g.val ≠ word.length := fun eq => endGap (Or.inr (Fin.ext eq))
          have le := Nat.le_of_lt_succ g.isLt
          omega
        exact blocks.hasCheckedComponentOrder_of_uncovered_nonterminal_of_smaller_span_parities
          stations checked top gm (@highest) inside covered smaller smallerParity
    exact orders word first x height order injective stations checked blocks top i g gm (@highest)
      turns noCertificate recursive incompatible coveredLater notMarked notInitial notUnmarkedFinal notAnchoredFinal notCertifiedFinal notCoveredFinal notCoveredPort notAlignedInitial notCoveredInitial notCoveredInitialPort notAnchoredInitial (fun _ => endGap) smaller smallerParity

private theorem flatFoldable_of_maximal_block_orders {first : Bool}
    {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
    (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true)
    (orders : ∀ (blocks : Blocks first x),
      (∀ a b : Gap word, blocks.index a = blocks.index b ↔
        topComponent checked (gapSegment order injective a) = topComponent checked (gapSegment order injective b)) →
      ∀ (i : Fin (blocks.boundaries + 1)) (g : Gap word), g ∈ blocks.columns i →
        (∀ {p}, p ∈ blocks.columns i → p ≠ g → height (gapRun word p) < height (gapRun word g)) →
        Nonempty (blocks.LocalWallOrder height i)) :
    FlatFoldable (Assignment.fromJunctions first word.get) := by
  classical
  obtain ⟨blocks, top⟩ := exists_blocks first order injective stations checked
  have assemble (i : Fin (blocks.boundaries + 1)) :
      ∃ result : blocks.LocalWallOrder height i, blocks.ExteriorPortOrder result := by
    by_cases nonempty : (blocks.columns i).Nonempty
    · obtain ⟨g, gm, highest⟩ := blocks.exists_highest_gap_of_nonempty checked top nonempty
      obtain ⟨result⟩ := orders blocks top i g gm (@highest)
      exact ⟨result, blocks.opposite_pages_at_span_ends checked top gm (@highest) result⟩
    · obtain ⟨result, _, ports⟩ := blocks.hasCheckedComponentOrder_of_no_retained_cuts (i := i)
        order injective stations checked top (fun _ kept => nonempty ⟨_, kept.1⟩)
      exact ⟨result, ports⟩
  choose result ports using assemble
  obtain ⟨layout, _⟩ := blocks.exists_layout_of_local_wall_orders injective result (by
    intro j k parity jCross kCross face
    exact (ports (blocks.index (rightTunnelColumn word j))) parity jCross kCross rfl face.symm)
  exact (flatFoldable_iff_tunnelWallOrder first word.get).mpr ⟨layout⟩

/-- Maximal sublevel orders give a static fold. Their overlap
comparisons and exposed interfaces suffice for global assembly. -/
theorem flatFoldable_of_maximal_sublevel_orders {first : Bool}
    {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
    (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true)
    (orders : ∀ g : Gap word, (gapSegment order injective g).IsTop →
      Nonempty (SublevelWallOrder order injective first (gapSegment order injective g))) :
    FlatFoldable (Assignment.fromJunctions first word.get) := by
  apply flatFoldable_of_maximal_block_orders order injective stations checked
  intro blocks top i g gm highest
  have maximal : (gapSegment order injective g).IsTop :=
    (blocks.highest_gap_eq_top_root checked top gm (@highest)).symm ▸
      (topComponent checked (gapSegment order injective g)).property
  obtain ⟨out⟩ := orders g maximal
  obtain ⟨result, _⟩ := out.to_block_order (blocks.columns_eq_sublevel checked top gm (@highest))
  exact ⟨result⟩

/-- Decompositions of the maximal components can use any enclosing
gap, including a ceiling below the highest gap. -/
theorem flatFoldable_of_ceiling_decompositions {first : Bool}
    {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
    (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true)
    (shapes : ∀ g : Gap word, (gapSegment order injective g).IsTop →
      ∃ enclosing, CeilingDecomposition order injective g enclosing) :
    FlatFoldable (Assignment.fromJunctions first word.get) := by
  apply flatFoldable_of_maximal_block_orders order injective stations checked
  intro blocks top i g gm highest
  have maximal : (gapSegment order injective g).IsTop :=
    (blocks.highest_gap_eq_top_root checked top gm (@highest)).symm ▸
      (topComponent checked (gapSegment order injective g)).property
  obtain ⟨_, shape⟩ := shapes g maximal
  obtain ⟨result, _, _, _⟩ := shape.assembleWithAnchor stations checked top gm (@highest)
  exact ⟨result⟩

/-- Compatible enclosure choices at every sublevel of a checked
drawing give a static fold. -/
theorem flatFoldable_of_local_ceiling_choices {first : Bool}
    {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
    (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true) {anchor : Gap word → Gap word}
    (choices : ∀ p : Gap word, LocalCeilingChoice order injective anchor p) :
    FlatFoldable (Assignment.fromJunctions first word.get) :=
  flatFoldable_of_ceiling_decompositions order injective stations checked
    (fun g _ => ⟨anchor g, .of_local_choices stations checked anchor (fun p _ => choices p)⟩)

/-- A checked drawing with exposed wall orders for all its maximal
overlap components. -/
def HasMaximalSublevelOrderDrawing (w : List Junction) : Prop :=
  ∃ (x : WordPoint w → Nat) (height : RunIndex w → Nat)
    (order : WordDrawingOrder x height) (injective : Function.Injective height),
    (∀ {s t}, IsStation w s → x s = x t → s = t) ∧
    check (drawWord x height) = true ∧
    ∀ g : Gap w, (gapSegment order injective g).IsTop →
      Nonempty (SublevelWallOrder order injective false (gapSegment order injective g))

/-- For soundness it suffices to find one checked drawing whose
maximal overlap components have exposed wall orders. -/
theorem solveAssignment_sound_of_maximal_sublevel_orders
    (drawings : ∀ w : List Junction, solveWordCached w = true → HasMaximalSublevelOrderDrawing w) :
    ∀ {n : Nat} (mv : Assignment (n + 1)), solveAssignment mv = true → FlatFoldable mv := by
  apply solveAssignment_sound_iff_word.mpr
  intro w accepted
  obtain ⟨x, height, order, injective, stations, checked, orders⟩ := drawings w accepted
  exact flatFoldable_of_maximal_sublevel_orders order injective stations checked orders

/-- The two residual ceiling obligations suffice for soundness of the
cached solver. -/
theorem solveAssignment_sound_of_remaining_ceiling_cases
    (orders : ∀ w, RemainingOrdersWithSpanSides w)
    (spans : ∀ w, RemainingSpanSides w)
    {n : Nat} (mv : Assignment (n + 1)) (accepted : solveAssignment mv = true) : FlatFoldable mv :=
  solveAssignment_sound_of_checkedComponentOrders
    (fun word => (checkedComponentOrders_and_spanSides_of_remaining orders spans word).1) mv accepted

/-- Diagram span parity is unconditional, so soundness reduces to
the remaining ceiling wall orders. -/
theorem solveAssignment_sound_of_remaining_orders
    (orders : ∀ w, RemainingOrdersWithSpanSides w)
    {n : Nat} (mv : Assignment (n + 1)) (accepted : solveAssignment mv = true) : FlatFoldable mv :=
  solveAssignment_sound_of_remaining_ceiling_cases orders
    (checkedSpanSides_iff_remaining.mp checkedSpanSides) mv accepted

/-- The word-length induction handles terminal rays before
passing the remaining components to its callback. -/
theorem checkedComponentOrders_of_remaining_after_terminal_ray
    (remaining : ∀ (word : List Junction) first (x : WordPoint word → Nat) (height : RunIndex word → Nat)
      (order : WordDrawingOrder x height) (injective : Function.Injective height)
      (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
      (checked : check (drawWord x height) = true) (blocks : Blocks first x),
      (∀ a b : Gap word, blocks.index a = blocks.index b ↔
        topComponent checked (gapSegment order injective a) = topComponent checked (gapSegment order injective b)) →
      ∀ i, ¬ blocks.InternalTurns i →
        ¬ blocks.HasCeilingOverSingleLowerRun height i →
        ¬ Nonempty (blocks.SpanningCoveredCeiling i order injective stations checked) →
        ¬ Nonempty (blocks.AlignedCoveredCeiling i order injective stations checked) →
        ¬ Nonempty (blocks.CutFreeUncoveredCeiling i order injective) →
        ¬ Nonempty (blocks.UncoveredChainCeiling i order injective stations checked) →
        ¬ Nonempty (blocks.TerminalPrefixCeiling i order injective) →
        ¬ Nonempty (blocks.FinalRunPrefixCeiling i order injective) →
        ¬ Nonempty (blocks.CoveredFinalRunPrefixCeiling i order injective) →
        ¬ Nonempty (blocks.NonterminalCeilingWithSeparatedPorts height i) →
        ¬ Nonempty (blocks.CoveredFinalRayWithLeftPorts (height := height) i) →
        ¬ Nonempty (blocks.CoveredTerminalRayCeiling i order injective) →
        ¬ Nonempty (blocks.UncoveredTerminalRayCeiling i order injective) →
        (∀ short : List Junction, short.length < word.length → CheckedComponentOrders short) →
        blocks.HasCheckedComponentOrder order injective i) :
    ∀ word, CheckedComponentOrders word := by
  apply checkedComponentOrders_of_remaining
  intro word first x height order injective stations checked blocks top i
    turns single spanning aligned cutFree chain terminal finalRun coveredFinal nonterminal smaller
  by_cases leftPorts : Nonempty (blocks.CoveredFinalRayWithLeftPorts (height := height) i)
  · obtain ⟨shape⟩ := leftPorts
    exact shape.assemble stations checked top smaller
  by_cases covered : Nonempty (blocks.CoveredTerminalRayCeiling i order injective)
  · obtain ⟨shape⟩ := covered
    exact blocks.hasCheckedComponentOrder_of_covered_terminal_ray stations checked top shape smaller
  by_cases uncovered : Nonempty (blocks.UncoveredTerminalRayCeiling i order injective)
  · obtain ⟨shape⟩ := uncovered
    exact blocks.hasCheckedComponentOrder_of_uncovered_terminal_ray stations checked top shape smaller
  · exact remaining word first x height order injective stations checked blocks top i
      turns single spanning aligned cutFree chain terminal finalRun coveredFinal nonterminal leftPorts covered uncovered smaller

/-- In the ceiling-order reduction, lower-component phase proofs
supply the entire span-parity obligation. -/
theorem solveAssignment_sound_of_remaining_orders_and_lower_visible_phases
    (orders : ∀ w, RemainingOrdersWithSpanSides w)
    (phases : ∀ w, RemainingLowerVisiblePhases w)
    {n : Nat} (mv : Assignment (n + 1)) (accepted : solveAssignment mv = true) : FlatFoldable mv :=
  solveAssignment_sound_of_remaining_ceiling_cases orders
    (checkedSpanSides_iff_remaining.mp fun w => checkedSpanSides_of_remaining_lower_visible_phases (phases w))
    mv accepted

end MapFolding.ComponentAssembly
