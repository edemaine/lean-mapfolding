import MapFolding.FinalCeilingOrders
import MapFolding.DisjointAnchors
import MapFolding.TerminalWindow
import MapFolding.NestedTerminalCeilings
import MapFolding.InitialCeilingRedraw
import MapFolding.RunHeightRedraw

namespace MapFolding.ComponentAssembly

open GluingCandidate RayDiagram StackAssembly TunnelInsertion TunnelWallOrder

variable {w : List Junction} {first : Bool} {x : WordPoint w → Nat} {h : RunIndex w → Nat}
variable {g c : Gap w}

private theorem compare_rising_in_lower_order
    (old : PartialWallOrder first w.get ((Finset.univ.erase g).erase c))
    (lower : ∀ p : Gap w, p ≠ g → p ≠ c → h (gapRun w p) < h (gapRun w g) ∧
      h (gapRun w p) < h (gapRun w c))
    (nested : ∀ {p q}, p ∈ (Finset.univ.erase g).erase c → q ∈ (Finset.univ.erase g).erase c →
      GapOverlap x p q → h (gapRun w p) < h (gapRun w q) →
      InsideTunnel (coordinateInterval old.coord p) (coordinateInterval old.coord q))
    {p q : Gap w} (path : Rising x h p q) (qm : q ∈ (Finset.univ.erase g).erase c) :
    InsideTunnel (coordinateInterval old.coord p) (coordinateInterval old.coord q) := by
  have keep {p q : Gap w} (lt : h (gapRun w p) < h (gapRun w q))
      (mem : q ∈ (Finset.univ.erase g).erase c) : p ∈ (Finset.univ.erase g).erase c := by
    have ne : q ≠ c ∧ q ≠ g := by simpa only [Finset.mem_erase, Finset.mem_univ, and_true] using mem
    obtain ⟨againstG, againstC⟩ := lower q ne.2 ne.1
    simp only [Finset.mem_erase, Finset.mem_univ, and_true]
    exact ⟨fun eq => againstC.not_gt (eq ▸ lt), fun eq => againstG.not_gt (eq ▸ lt)⟩
  induction path with
  | single edge => exact nested (keep edge.2 qm) qm edge.1 edge.2
  | tail _ edge ih =>
    have mm := keep edge.2 qm
    have inside := ih mm
    have encloses := nested mm qm edge.1 edge.2
    exact ⟨encloses.1.trans inside.1, inside.2.trans encloses.2⟩

/-- Fill in ordered coordinates for the two removed ceilings solely
to apply the geometric exposure lemma to retained walls. -/
private theorem exposed_by_gap_geometry
    (order : WordDrawingOrder x h) (injective : Function.Injective h)
    (stations : ∀ {s t}, IsStation w s → x s = x t → s = t)
    (checked : check (drawWord x h) = true)
    (topCompatible : h (gapRun w g) < h (gapRun w c) → ¬ GapOverlap x g c)
    (lower : ∀ p : Gap w, p ≠ g → p ≠ c → h (gapRun w p) < h (gapRun w g) ∧
      h (gapRun w p) < h (gapRun w c))
    (old : PartialWallOrder first w.get ((Finset.univ.erase g).erase c))
    (nested : ∀ {p q}, p ∈ (Finset.univ.erase g).erase c → q ∈ (Finset.univ.erase g).erase c →
      GapOverlap x p q → h (gapRun w p) < h (gapRun w q) →
      InsideTunnel (coordinateInterval old.coord p) (coordinateInterval old.coord q))
    {p : Gap w} (pm : p ∈ (Finset.univ.erase g).erase c)
    {k : Fin w.length} (kept : RetainedCut ((Finset.univ.erase g).erase c) k)
    (free : GapExposesLink x h p k) (a b : Bool) :
    let e := link w.get k b
    ¬ BetweenWalls (old.coord e.1) (old.coord e.2) (old.coord (a, p)) := by
  classical
  let cols := (Finset.univ.erase g).erase c
  let e := link w.get k b
  have nest {i j : Gap w} (walk : Rising x h i j) (jm : j ∈ cols) :=
    compare_rising_in_lower_order old lower (@nested) walk jm
  rcases free with through | ⟨l, r⟩ | ⟨l, r⟩ | rayPair
  · let bound := (Finset.univ : Finset (Wall w.length)).sup old.coord + 3
    let coord (wall : Wall w.length) : Nat :=
      if wall.2 ∈ cols then old.coord wall + 2
      else if wall.2 = g then (if wall.1 then bound + 1 else 0)
      else if wall.1 then bound else 1
    have before (wall : Wall w.length) : old.coord wall + 2 < bound := by
      have le := Finset.le_sup (f := old.coord) (Finset.mem_univ wall)
      omega
    have gAbsent : g ∉ cols := by simp [cols]
    have cAbsent : c ∉ cols := by simp [cols]
    have ordered (i : Gap w) : coord (false, i) < coord (true, i) := by
      by_cases mem : i ∈ cols
      · simpa only [coord, ite_eq_left mem, Nat.add_lt_add_iff_right] using old.ordered i mem
      · by_cases atG : i = g
        · subst i
          simp [coord, gAbsent, bound]
        · simp [coord, mem, atG, bound]
    have cap {i : Gap w} (outside : i ∉ cols) : i = g ∨ i = c := by
      by_contra! no
      exact outside (by simp [cols, no.1, no.2])
    have nesting {i j : Gap w} (overlap : GapOverlap x i j)
        (low : h (gapRun w i) < h (gapRun w j)) :
        InsideTunnel (coordinateInterval coord i) (coordinateInterval coord j) := by
      by_cases hm : i ∈ cols
      · by_cases jm : j ∈ cols
        · simpa only [InsideTunnel, coordinateInterval, coord, ite_eq_left hm, ite_eq_left jm,
            Nat.add_lt_add_iff_right] using nested hm jm overlap low
        · have upperBound := before (true, i)
          by_cases atG : j = g
          · subst j
            simp only [InsideTunnel, coordinateInterval, coord, ite_eq_left hm, ite_eq_right gAbsent,
              ↓reduceIte, Bool.false_eq_true]
            omega
          · simp only [InsideTunnel, coordinateInterval, coord, ite_eq_left hm, ite_eq_right jm, atG,
              Bool.false_eq_true, ite_false, ite_true]
            omega
      · have outside := cap hm
        by_cases jm : j ∈ cols
        · have ne : j ≠ c ∧ j ≠ g := by simpa only [cols, Finset.mem_erase, Finset.mem_univ, and_true] using jm
          obtain ⟨lg, lc⟩ := lower j ne.2 ne.1
          rcases outside with rfl | rfl
          · exact (lg.not_gt low).elim
          · exact (lc.not_gt low).elim
        · rcases outside with iG | iC <;> rcases cap jm with jG | jC
          · subst i
            subst j
            exact ((lt_irrefl _) low).elim
          · subst i
            subst j
            exact (topCompatible low overlap).elim
          · subst i
            subst j
            have different : c ≠ g := fun eq => (lt_irrefl _) (eq ▸ low)
            simp [InsideTunnel, coordinateInterval, coord, gAbsent, cAbsent, different, bound]
          · subst i
            subst j
            exact ((lt_irrefl _) low).elim
    have avoided := RayStationStack.through_gap_exposed order injective (fun {_ _} => stations) checked
      coord ordered (fun {_ _} => nesting) through b a
    change ¬ BetweenWalls (coord e.1) (coord e.2) (coord (a, p)) at avoided
    simpa only [coord, ite_eq_left (show e.1.2 ∈ cols from kept.1),
      ite_eq_left (show e.2.2 ∈ cols from kept.2), ite_eq_left (show p ∈ cols from pm), BetweenWalls, Nat.add_lt_add_iff_right]
      using avoided
  · have lInside := nest l pm
    have rInside := nest r pm
    have lWide := old.ordered _ kept.1
    have rWide := old.ordered _ kept.2
    cases a <;> cases b <;> cases isRay : (w.get k).switchWalls <;>
      simp only [link, isRay, Bool.xor_false, Bool.true_xor, Bool.false_xor, Bool.not_true,
        InsideTunnel, coordinateInterval, BetweenWalls] at lInside rInside ⊢ <;> omega
  · have lInside := nest l kept.1
    have rInside := nest r kept.2
    have width := old.ordered _ pm
    cases isRay : (w.get k).switchWalls
    · cases a <;> cases b <;> simp only [link, isRay, Bool.xor_false, InsideTunnel, coordinateInterval,
        BetweenWalls] at lInside rInside ⊢ <;> omega
    · rcases ray_columns_disjoint_in_partial_order old kept isRay with sep | sep <;>
        simp only [BelowTunnel, InsideTunnel, coordinateInterval] at sep lInside rInside <;> omega

  · obtain ⟨r, far, host, rayK, rayR, opposite, ⟨q, which, above⟩, along, apart⟩ := rayPair
    have sameHeight : h (gapRun w r.castSucc) = h (gapRun w r.succ) :=
      congrArg h (ray_same_run r rayR)
    have higher : h (gapRun w r.castSucc) < h (gapRun w q) := by
      cases which <;> simpa only [rayEnd, Bool.false_eq_true, ite_false, ite_true, ← sameHeight]
        using above.height_lt
    have distinct : r.castSucc ≠ r.succ := by
      intro eq
      have val := congrArg Fin.val eq
      simp only [Fin.val_castSucc, Fin.val_succ] at val
      omega
    have both : r.castSucc ∈ cols ∧ r.succ ∈ cols := by
      by_contra gone
      have removed {i : Gap w} (none : i ∉ cols) : i = g ∨ i = c := by
        by_cases atC : i = c
        · exact Or.inr atC
        · exact Or.inl (by simpa [cols, atC] using none)
      have absentTogether {i j : Gap w} (eq : h (gapRun w i) = h (gapRun w j)) (lost : i ∉ cols) :
          j ∉ cols := by
        intro jm
        have mem : j ≠ c ∧ j ≠ g := by simpa [cols] using jm
        rcases removed lost with old | old
        · exact (lower _ mem.2 mem.1).1.ne (eq.symm.trans (congrArg (h ∘ gapRun w) old))
        · exact (lower _ mem.2 mem.1).2.ne (eq.symm.trans (congrArg (h ∘ gapRun w) old))
      have missing : r.castSucc ∉ cols ∧ r.succ ∉ cols := by
        by_cases retained : r.castSucc ∈ cols
        · have lost : r.succ ∉ cols := fun mem => gone ⟨retained,mem⟩
          exact ⟨absentTogether sameHeight.symm lost,lost⟩
        · exact ⟨retained,absentTogether sameHeight retained⟩
      have impossible (levelG : h (gapRun w r.castSucc) = h (gapRun w g))
          (levelC : h (gapRun w r.castSucc) = h (gapRun w c)) : False := by
        have gLow := levelG.symm.trans_lt higher
        have cLow := levelC.symm.trans_lt higher
        exact (lower q (gLow.ne.symm ∘ congrArg (h ∘ gapRun w))
          (cLow.ne.symm ∘ congrArg (h ∘ gapRun w))).1.not_gt gLow
      rcases removed missing.1 with l | l <;> rcases removed missing.2 with right | right
      · exact distinct (l.trans right.symm)
      · exact impossible (congrArg (h ∘ gapRun w) l) (sameHeight.trans (congrArg (h ∘ gapRun w) right))
      · exact impossible (sameHeight.trans (congrArg (h ∘ gapRun w) right)) (congrArg (h ∘ gapRun w) l)
      · exact distinct (l.trans right.symm)
    have chooseMem (i : Fin w.length) (pair : RetainedCut cols i) (side : Bool) :
        rayEnd i side ∈ cols := by cases side <;> first | exact pair.1 | exact pair.2
    have asNest {i j : Gap w} (jm : j ∈ cols)
        (rel : i = j ∨ Rising x h i j) :
        i = j ∨ InsideTunnel (coordinateInterval old.coord i) (coordinateInterval old.coord j) :=
      rel.imp id (fun path => compare_rising_in_lower_order old lower (@nested) path jm)
    exact ray_side_exposes_link old.coord (old.ordered p pm)
      (fun side => old.ordered _ (chooseMem k kept side)) rayK rayR
      (old.step k kept) (old.step r both) (opposite first)
      (asNest (chooseMem r both host) along) (asNest (chooseMem r both (!host)) apart) a b

/-- The drawing puts the required gaps and attaching ports inside an
anchor, and gives the port and anchor the same link intervals. -/
def CeilingAnchorInDrawing {w : List Junction} (x : WordPoint w → Nat) (h : RunIndex w → Nat)
    (cols : Finset (Gap w)) (roof anchor : Gap w) : Prop :=
  (∀ i ∈ cols, GapOverlap x i roof → i = anchor ∨ Rising x h i anchor) ∧
  ∀ j, IncidentCut cols roof j →
    portColumn roof j = anchor ∨
      Rising x h (portColumn roof j) anchor ∧
      ∀ k, RetainedCut cols k → j.val % 2 = k.val % 2 →
        GapLinkRegionAgreement x h (portColumn roof j) anchor k

/-- Rising paths put the two gaps in opposite incident tunnels of a
ray whose columns occur in the inherited order. -/
def SeparatedByRetainedRay {w : List Junction} (x : WordPoint w → Nat) (h : RunIndex w → Nat)
    (cols : Finset (Gap w)) (p q : Gap w) : Prop :=
  ∃ k : Fin w.length, RetainedCut cols k ∧ (w.get k).switchWalls = true ∧
    ((p = k.castSucc ∨ Rising x h p k.castSucc) ∧ (q = k.succ ∨ Rising x h q k.succ) ∨
      (q = k.castSucc ∨ Rising x h q k.castSucc) ∧ (p = k.succ ∨ Rising x h p k.succ))

private theorem below_of_rising_to_separated_tunnels
    (old : PartialWallOrder first w.get ((Finset.univ.erase g).erase c))
    (lower : ∀ p : Gap w, p ≠ g → p ≠ c → h (gapRun w p) < h (gapRun w g) ∧
      h (gapRun w p) < h (gapRun w c))
    (nested : ∀ {a b}, a ∈ (Finset.univ.erase g).erase c → b ∈ (Finset.univ.erase g).erase c →
      GapOverlap x a b → h (gapRun w a) < h (gapRun w b) →
      InsideTunnel (coordinateInterval old.coord a) (coordinateInterval old.coord b))
    {a b u v : Gap w} (um : u ∈ (Finset.univ.erase g).erase c) (vm : v ∈ (Finset.univ.erase g).erase c)
    (below : BelowTunnel (coordinateInterval old.coord u) (coordinateInterval old.coord v))
    (aFits : a = u ∨ Rising x h a u) (bFits : b = v ∨ Rising x h b v) :
    BelowTunnel (coordinateInterval old.coord a) (coordinateInterval old.coord b) := by
  have rightBound : old.coord (true, a) ≤ old.coord (true, u) :=
    aFits.elim (fun eq => eq ▸ le_rfl)
      (fun rise => (compare_rising_in_lower_order old lower (@nested) rise um).2.le)
  have leftBound : old.coord (false, v) ≤ old.coord (false, b) :=
    bFits.elim (fun eq => eq ▸ le_rfl)
      (fun rise => (compare_rising_in_lower_order old lower (@nested) rise vm).1.le)
  exact rightBound.trans_lt (below.trans_le leftBound)

private theorem SeparatedByRetainedRay.realize
    (old : PartialWallOrder first w.get ((Finset.univ.erase g).erase c))
    (lower : ∀ p : Gap w, p ≠ g → p ≠ c → h (gapRun w p) < h (gapRun w g) ∧
      h (gapRun w p) < h (gapRun w c))
    (nested : ∀ {a b}, a ∈ (Finset.univ.erase g).erase c → b ∈ (Finset.univ.erase g).erase c →
      GapOverlap x a b → h (gapRun w a) < h (gapRun w b) →
      InsideTunnel (coordinateInterval old.coord a) (coordinateInterval old.coord b))
    {p q : Gap w} (separation : SeparatedByRetainedRay x h ((Finset.univ.erase g).erase c) p q) :
    BelowTunnel (coordinateInterval old.coord p) (coordinateInterval old.coord q) ∨
      BelowTunnel (coordinateInterval old.coord q) (coordinateInterval old.coord p) := by
  let transfer := @below_of_rising_to_separated_tunnels w first x h g c old lower (@nested)
  obtain ⟨k, kept, ray, sides⟩ := separation
  rcases sides with ⟨pLeft, qRight⟩ | ⟨qLeft, pRight⟩ <;>
    rcases ray_columns_disjoint_in_partial_order old kept ray with lr | rl
  · exact Or.inl (transfer kept.1 kept.2 lr pLeft qRight)
  · exact Or.inr (transfer kept.2 kept.1 rl qRight pLeft)
  · exact Or.inr (transfer kept.1 kept.2 lr qLeft pRight)
  · exact Or.inl (transfer kept.2 kept.1 rl pRight qLeft)

/-- A directed step between the two incident tunnels of a retained ray. -/
def RetainedRayBelow {w : List Junction} (first : Bool) (cols : Finset (Gap w)) (p q : Gap w) : Prop :=
  ∃ (k : Fin w.length) (side : Bool), RetainedCut cols k ∧ (w.get k).switchWalls = true ∧
    rayEndBelow first w.get k side = true ∧ p = rayEnd k side ∧ q = rayEnd k (!side)

private theorem RetainedRayBelow.realize {cols : Finset (Gap w)}
    (old : PartialWallOrder first w.get cols) {p q : Gap w} (edge : RetainedRayBelow first cols p q) :
    p ∈ cols ∧ BelowTunnel (coordinateInterval old.coord p) (coordinateInterval old.coord q) := by
  obtain ⟨k, side, kept, isRay, direction, rfl, rfl⟩ := edge
  have step := old.step k kept
  have member : rayEnd k side ∈ cols := by cases side <;> first | exact kept.1 | exact kept.2
  refine ⟨member, ?_⟩
  cases kind : w.get k <;> cases phase : tunnelPhase first w.get k.castSucc <;> cases side <;>
    simp_all [Junction.switchWalls, rayEndBelow, rayEnd, TunnelStep]

/-- A retained ray separates the anchors directly, or the anchors lie
in the ends of a directed ray chain for either initial phase. -/
def SeparatedByRetainedRays {w : List Junction} (x : WordPoint w → Nat) (h : RunIndex w → Nat)
    (cols : Finset (Gap w)) (p q : Gap w) : Prop :=
  SeparatedByRetainedRay x h cols p q ∨
    ∃ a ∈ cols, ∃ b ∈ cols, (p = a ∨ Rising x h p a) ∧ (q = b ∨ Rising x h q b) ∧
      ∀ first, Relation.TransGen (RetainedRayBelow first cols) a b ∨
        Relation.TransGen (RetainedRayBelow first cols) b a

private theorem SeparatedByRetainedRays.realize
    (old : PartialWallOrder first w.get ((Finset.univ.erase g).erase c))
    (lower : ∀ p : Gap w, p ≠ g → p ≠ c → h (gapRun w p) < h (gapRun w g) ∧
      h (gapRun w p) < h (gapRun w c))
    (nested : ∀ {a b}, a ∈ (Finset.univ.erase g).erase c → b ∈ (Finset.univ.erase g).erase c →
      GapOverlap x a b → h (gapRun w a) < h (gapRun w b) →
      InsideTunnel (coordinateInterval old.coord a) (coordinateInterval old.coord b))
    {p q : Gap w} (separation : SeparatedByRetainedRays x h ((Finset.univ.erase g).erase c) p q) :
    BelowTunnel (coordinateInterval old.coord p) (coordinateInterval old.coord q) ∨
      BelowTunnel (coordinateInterval old.coord q) (coordinateInterval old.coord p) := by
  rcases separation with ray | ⟨a, am, b, bm, pFits, qFits, chains⟩
  · exact ray.realize old lower (@nested)
  have chainBelow {u v : Gap w}
      (chain : Relation.TransGen (RetainedRayBelow first ((Finset.univ.erase g).erase c)) u v) :
      BelowTunnel (coordinateInterval old.coord u) (coordinateInterval old.coord v) := by
    induction chain with
    | single step => exact (step.realize old).2
    | tail _ step ih =>
      obtain ⟨mem, next⟩ := step.realize old
      exact ih.trans ((old.ordered _ mem).trans next)
  exact (chains first).imp
    (fun ab => below_of_rising_to_separated_tunnels old lower (@nested) am bm (chainBelow ab) pFits qFits)
    (fun ba => below_of_rising_to_separated_tunnels old lower (@nested) bm am (chainBelow ba) qFits pFits)

/-- Two anchors inferred from the drawing use disjoint tunnels certified
by retained rays or serve turns on different pages. -/
def DisjointCeilingAnchorsInDrawing {w : List Junction} (x : WordPoint w → Nat) (h : RunIndex w → Nat)
    (g c : Gap w) : Prop :=
  let cols := (Finset.univ.erase g).erase c
  ∃ q ∈ cols, ∃ r ∈ cols,
    CeilingAnchorInDrawing x h cols g q ∧ CeilingAnchorInDrawing x h cols c r ∧
    (SeparatedByRetainedRays x h cols q r ∨
      ∀ j k, IncidentCut cols g j → IncidentCut cols c k → j.val % 2 ≠ k.val % 2)

/-- The rising paths and link regions in a drawing give valid
insertion slots in any wall order of the retained gaps. -/
theorem CeilingAnchorInDrawing.realize (order : WordDrawingOrder x h)
    (injective : Function.Injective h)
    (stations : ∀ {s t}, IsStation w s → x s = x t → s = t)
    (checked : check (drawWord x h) = true)
    (topCompatible : h (gapRun w g) < h (gapRun w c) → ¬ GapOverlap x g c)
    (lower : ∀ p : Gap w, p ≠ g → p ≠ c → h (gapRun w p) < h (gapRun w g) ∧
      h (gapRun w p) < h (gapRun w c))
    (old : PartialWallOrder first w.get ((Finset.univ.erase g).erase c))
    (nested : ∀ {p q}, p ∈ (Finset.univ.erase g).erase c → q ∈ (Finset.univ.erase g).erase c →
      GapOverlap x p q → h (gapRun w p) < h (gapRun w q) →
      InsideTunnel (coordinateInterval old.coord p) (coordinateInterval old.coord q))
    {roof anchor : Gap w} (absent : roof ∉ (Finset.univ.erase g).erase c)
    (am : anchor ∈ (Finset.univ.erase g).erase c)
    {required : Finset (Gap w)} (kept : required ⊆ (Finset.univ.erase g).erase c)
    (contacts : required ⊆ highestGapContacts x roof)
    (fits : CeilingAnchorInDrawing x h ((Finset.univ.erase g).erase c) roof anchor) :
    AnchorPlacement old roof anchor required := by
  classical
  let cols := (Finset.univ.erase g).erase c
  have nest {a b : Gap w} (path : Rising x h a b) (bm : b ∈ cols) :=
    compare_rising_in_lower_order old lower (@nested) path bm
  refine ⟨am, kept, fun p im => (fits.1 p (kept im) (mem_highestGapContacts.mp (contacts im)).2).imp
      id (fun path => nest path am),
    fun j inc => (fits.2 j inc).imp id (fun path => nest path.1 am), ?_⟩
  intro j k inc kept side a b
  rcases fits.2 j inc with same | ⟨path, links⟩
  · have different : j ≠ k := by
      intro eq
      subst k
      exact absent (inc.elim (fun atRoof => atRoof.1 ▸ kept.1) (fun atRoof => atRoof.1 ▸ kept.2))
    have portNe : portColumn roof j ≠ k.castSucc ∧ portColumn roof j ≠ k.succ := by
      have jVals : j.val ≠ k.val := fun eq => different (Fin.ext eq)
      unfold portColumn
      split <;> constructor <;> intro eq <;>
        have vals := congrArg Fin.val eq <;> simp only [Fin.val_castSucc, Fin.val_succ] at vals <;> omega
    let e := link w.get k b
    have l : old.coord e.1 ≠ old.coord (a, anchor) := fun eq =>
      portNe.1.symm ((congrArg Prod.snd (old.distinct kept.1 am eq)).trans same.symm)
    have r : old.coord e.2 ≠ old.coord (a, anchor) := fun eq =>
      portNe.2.symm ((congrArg Prod.snd (old.distinct kept.2 am eq)).trans same.symm)
    simpa only [same, e] using betweenOuterSlot_iff_of_ne a l r
  · exact GapLinkRegionAgreement.compare_around_anchor old (@nest) am (port_mem inc) path kept
      (fun im free => exposed_by_gap_geometry order injective (fun {_ _} => stations) checked
        topCompatible lower old (@nested) im kept free) (links k kept side) a b

/-- Any compatible order on the lower gaps realizes the two anchor
placements certified by the drawing. -/
theorem DisjointCeilingAnchorsInDrawing.realize (order : WordDrawingOrder x h)
    (injective : Function.Injective h)
    (stations : ∀ {s t}, IsStation w s → x s = x t → s = t)
    (checked : check (drawWord x h) = true) (separate : ¬ GapOverlap x g c)
    (lower : ∀ p : Gap w, p ≠ g → p ≠ c → h (gapRun w p) < h (gapRun w g) ∧
      h (gapRun w p) < h (gapRun w c))
    (old : PartialWallOrder first w.get ((Finset.univ.erase g).erase c))
    (nested : ∀ {p q}, p ∈ (Finset.univ.erase g).erase c → q ∈ (Finset.univ.erase g).erase c →
      GapOverlap x p q → h (gapRun w p) < h (gapRun w q) →
      InsideTunnel (coordinateInterval old.coord p) (coordinateInterval old.coord q))
    (anchors : DisjointCeilingAnchorsInDrawing x h g c) :
    DisjointCeilingAnchors first x h g c := by
  classical
  let cols := (Finset.univ.erase g).erase c
  obtain ⟨q, qm, r, rm, left, right, distinct⟩ := anchors
  have keepG : highestGapContacts x g ⊆ cols := by
    intro i im
    obtain ⟨ne, contact⟩ := mem_highestGapContacts.mp im
    exact Finset.mem_erase.mpr ⟨fun eq => separate (eq ▸ contact.symm),
      Finset.mem_erase.mpr ⟨ne, Finset.mem_univ _⟩⟩
  have keepC : highestGapContacts x c ⊆ cols := by
    intro i im
    obtain ⟨ne, contact⟩ := mem_highestGapContacts.mp im
    exact Finset.mem_erase.mpr ⟨ne, Finset.mem_erase.mpr ⟨fun eq => separate (eq ▸ contact), Finset.mem_univ _⟩⟩
  refine ⟨old, q, r, fun _ pm _ sm low overlap => nested pm sm overlap low,
    left.realize order injective (fun {_ _} => stations) checked (fun _ => separate) lower old (@nested)
      (by simp) qm keepG (fun _ pm => pm),
    right.realize order injective (fun {_ _} => stations) checked (fun _ => separate) lower old (@nested)
      (by simp) rm keepC (fun _ pm => pm), ?_⟩
  exact distinct.elim (fun ray => (ray.realize old lower (@nested)).imp_right Or.inl) (Or.inr ∘ Or.inr)

/-- The two terminal ceilings can use the same anchor, or the lower
ceiling's anchor can lie inside the higher one's. The turns must
use different folded pages. -/
def NestedTerminalCeilingAnchorsInDrawing {w : List Junction} (x : WordPoint w → Nat) (h : RunIndex w → Nat)
    (g c : Gap w) : Prop :=
  let cols := (Finset.univ.erase g).erase c
  w.length % 2 = 0 ∧ ∃ q ∈ cols, ∃ r ∈ cols,
    CeilingAnchorInDrawing x h cols g q ∧ CeilingAnchorInDrawing x h cols c r ∧
    (r = q ∨ Rising x h r q)

/-- On a shared page the lower anchor can lie inside the higher port
or be separated from it by retained rays. The lower port can also
contain the higher port. -/
def NestedTerminalCeilingAnchorsWithClearPorts {w : List Junction}
    (x : WordPoint w → Nat) (h : RunIndex w → Nat) (g c : Gap w) : Prop :=
  let cols := (Finset.univ.erase g).erase c
  ∃ q ∈ cols, ∃ r ∈ cols,
    CeilingAnchorInDrawing x h cols g q ∧ CeilingAnchorInDrawing x h cols c r ∧
    (r = q ∨ Rising x h r q) ∧
    ∀ j k, IncidentCut cols c j → IncidentCut cols g k → j.val % 2 = k.val % 2 →
      Rising x h r (portColumn g k) ∨ SeparatedByRetainedRays x h cols r (portColumn g k) ∨
        Rising x h (portColumn g k) (portColumn c j)

theorem NestedTerminalCeilingAnchorsInDrawing.with_clear_ports
    {w : List Junction} {x : WordPoint w → Nat} {h : RunIndex w → Nat} {g c : Gap w}
    (anchors : NestedTerminalCeilingAnchorsInDrawing x h g c)
    (ends : (g = 0 ∧ c = Fin.last w.length) ∨ (c = 0 ∧ g = Fin.last w.length)) :
    NestedTerminalCeilingAnchorsWithClearPorts x h g c := by
  obtain ⟨even, q, qm, r, rm, outer, inner, wraps⟩ := anchors
  exact ⟨q, qm, r, rm, outer, inner, wraps, fun j k jNew kNew same =>
    (different_pages_at_even_terminal_ceilings even ends k j kNew jNew same.symm).elim⟩

/-- The lower ceiling's links stay in one region of the higher turn
on any shared page, including when either ceiling is interior. -/
theorem NestedTerminalCeilingAnchorsWithClearPorts.exists_layout_of_lower_order
    (order : WordDrawingOrder x h) (injective : Function.Injective h)
    (stations : ∀ {s t}, IsStation w s → x s = x t → s = t)
    (checked : check (drawWord x h) = true)
    (separate : ∀ j : Fin w.length, ¬ (j.castSucc = g ∧ j.succ = c) ∧ ¬ (j.castSucc = c ∧ j.succ = g))
    (low : h (gapRun w c) < h (gapRun w g))
    (below : ∀ p : Gap w, p ≠ g → p ≠ c → h (gapRun w p) < h (gapRun w c))
    (old : PartialWallOrder first w.get ((Finset.univ.erase g).erase c))
    (nested : ∀ p ∈ (Finset.univ.erase g).erase c, ∀ q ∈ (Finset.univ.erase g).erase c,
      h (gapRun w p) < h (gapRun w q) → GapOverlap x p q →
      InsideTunnel (coordinateInterval old.coord p) (coordinateInterval old.coord q))
    (anchors : NestedTerminalCeilingAnchorsWithClearPorts x h g c) :
    ∃ layout : TunnelWallOrder first w.get, RespectsTunnelNesting layout x h := by
  classical
  let cols := (Finset.univ.erase g).erase c
  have lower (p : Gap w) (oldG : p ≠ g) (oldC : p ≠ c) :
      h (gapRun w p) < h (gapRun w g) ∧ h (gapRun w p) < h (gapRun w c) :=
    ⟨(below p oldG oldC).trans low, below p oldG oldC⟩
  obtain ⟨q, qm, r, rm, outer, inner, wraps, clear⟩ := anchors
  have nested' {p q : Gap w} (pm : p ∈ cols) (qm : q ∈ cols)
      (ov : GapOverlap x p q) (lt : h (gapRun w p) < h (gapRun w q)) :
      InsideTunnel (coordinateInterval old.coord p) (coordinateInterval old.coord q) :=
    nested p pm q qm lt ov
  have compatible (lt : h (gapRun w g) < h (gapRun w c)) : ¬ GapOverlap x g c := (low.not_gt lt).elim
  have keepG : (highestGapContacts x g).erase c ⊆ cols := by
    intro p pm
    obtain ⟨notC, contact⟩ := Finset.mem_erase.mp pm
    exact Finset.mem_erase.mpr ⟨notC, Finset.mem_erase.mpr ⟨(mem_highestGapContacts.mp contact).1, Finset.mem_univ _⟩⟩
  have keepC : (highestGapContacts x c).erase g ⊆ cols := by
    intro p pm
    obtain ⟨notG, contact⟩ := Finset.mem_erase.mp pm
    exact Finset.mem_erase.mpr ⟨(mem_highestGapContacts.mp contact).1, Finset.mem_erase.mpr ⟨notG, Finset.mem_univ _⟩⟩
  have outerAnchor : AnchorPlacement old g q ((highestGapContacts x g).erase c) :=
    outer.realize order injective (fun {_ _} => stations) checked compatible lower old (@nested')
      (by simp) qm keepG (fun _ pm => Finset.mem_of_mem_erase pm)
  have innerAnchor : AnchorPlacement old c r ((highestGapContacts x c).erase g) :=
    inner.realize order injective (fun {_ _} => stations) checked compatible lower old (@nested')
      (by simp) rm keepC (fun _ pm => Finset.mem_of_mem_erase pm)
  have inside : old.coord (false, q) ≤ old.coord (false, r) ∧
      old.coord (true, r) ≤ old.coord (true, q) := by
    rcases wraps with rfl | path
    · exact ⟨le_rfl, le_rfl⟩
    · have box := compare_rising_in_lower_order old lower (@nested') path qm
      exact ⟨box.1.le, box.2.le⟩
  apply exists_layout_of_nested_ceiling_spans_of_clear_ports order separate low below old nested
    outerAnchor.as_span innerAnchor.as_span inside inside
  intro j k jNew kNew same
  rcases clear j k jNew kNew same with rise | ray | aroundPort
  · exact Or.inr (Or.inr (Or.inl (compare_rising_in_lower_order old lower (@nested') rise (port_mem kNew))))
  · exact (ray.realize old lower (@nested')).imp_right Or.inl
  · exact Or.inr (Or.inr (Or.inr (compare_rising_in_lower_order old lower (@nested') aroundPort (port_mem jNew))))

/-- Both end runs can be pruned together to give the lower order. -/
theorem NestedTerminalCeilingAnchorsWithClearPorts.exists_layout
    (order : WordDrawingOrder x h) (injective : Function.Injective h)
    (stations : ∀ {s t}, IsStation w s → x s = x t → s = t)
    (checked : check (drawWord x h) = true)
    (long : 1 < w.length)
    (ends : (g = 0 ∧ c = Fin.last w.length) ∨ (c = 0 ∧ g = Fin.last w.length))
    (low : h (gapRun w c) < h (gapRun w g))
    (below : ∀ p : Gap w, p ≠ g → p ≠ c → h (gapRun w p) < h (gapRun w c))
    (smaller : ∀ u : List Junction, drawingSize u < drawingSize w → CompatibleDrawingOrders u)
    (anchors : NestedTerminalCeilingAnchorsWithClearPorts x h g c) :
    ∃ layout : TunnelWallOrder first w.get, RespectsTunnelNesting layout x h := by
  classical
  let cols := (Finset.univ.erase g).erase c
  have lower (p : Gap w) (oldG : p ≠ g) (oldC : p ≠ c) :
      h (gapRun w p) < h (gapRun w g) ∧ h (gapRun w p) < h (gapRun w c) :=
    ⟨(below p oldG oldC).trans low, below p oldG oldC⟩
  have middle : ∃ old : PartialWallOrder first w.get cols,
      ∀ p ∈ cols, ∀ q ∈ cols, h (gapRun w p) < h (gapRun w q) → GapOverlap x p q →
        InsideTunnel (coordinateInterval old.coord p) (coordinateInterval old.coord q) := by
    rcases ends with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact exists_lower_order_between_terminal_ceilings order injective checked long lower smaller
    · rw [show cols = (Finset.univ.erase 0).erase (Fin.last w.length) from Finset.erase_right_comm]
      exact exists_lower_order_between_terminal_ceilings order injective checked long
        (fun p oldC oldG => (lower p oldG oldC).symm) smaller
  obtain ⟨old, nested⟩ := middle
  exact anchors.exists_layout_of_lower_order order injective (fun {_ _} => stations) checked
    (separate_terminal_ceilings long ends) low below old nested

/-- Either traversal end can supply the retained order for the two
nested anchor placements. -/
theorem NestedTerminalCeilingAnchorsWithClearPorts.exists_layout_of_terminal_ceiling
    (order : WordDrawingOrder x h) (injective : Function.Injective h)
    (stations : ∀ {s t}, IsStation w s → x s = x t → s = t)
    (checked : check (drawWord x h) = true)
    (ends : SeparatedTerminalCeilings g c)
    (low : h (gapRun w c) < h (gapRun w g))
    (below : ∀ p : Gap w, p ≠ g → p ≠ c → h (gapRun w p) < h (gapRun w c))
    (smaller : ∀ u : List Junction, drawingSize u < drawingSize w → CompatibleDrawingOrders u)
    (anchors : NestedTerminalCeilingAnchorsWithClearPorts x h g c) :
    ∃ layout : TunnelWallOrder first w.get, RespectsTunnelNesting layout x h := by
  obtain ⟨old, nested⟩ := ends.exists_lower_order order injective checked low below smaller first
  exact anchors.exists_layout_of_lower_order order injective (fun {_ _} => stations) checked
    ends.separate low below old nested

/-- An interior roof and a nonadjacent final ceiling can both use anchors
below them. Prune the final run first to obtain the inherited order. -/
theorem NestedTerminalCeilingAnchorsWithClearPorts.exists_layout_of_final_lower_ceiling
    (order : WordDrawingOrder x h) (injective : Function.Injective h)
    (stations : ∀ {s t}, IsStation w s → x s = x t → s = t)
    (checked : check (drawWord x h) = true)
    (final : c = Fin.last w.length) (interior : 0 < g.val) (away : g.val + 1 < w.length)
    (low : h (gapRun w c) < h (gapRun w g))
    (below : ∀ p : Gap w, p ≠ g → p ≠ c → h (gapRun w p) < h (gapRun w c))
    (smaller : ∀ u : List Junction, drawingSize u < drawingSize w → CompatibleDrawingOrders u)
    (anchors : NestedTerminalCeilingAnchorsWithClearPorts x h g c) :
    ∃ layout : TunnelWallOrder first w.get, RespectsTunnelNesting layout x h :=
  anchors.exists_layout_of_terminal_ceiling order injective (fun {_ _} => stations) checked
    (Or.inl (Or.inr ⟨final, interior, away⟩)) low below smaller

/-- When the higher ceiling is final, its deletion leaves the lower
order regardless of where the other nonadjacent ceiling occurs. -/
theorem NestedTerminalCeilingAnchorsWithClearPorts.exists_layout_of_final_highest_ceiling
    (order : WordDrawingOrder x h) (injective : Function.Injective h)
    (stations : ∀ {s t}, IsStation w s → x s = x t → s = t)
    (checked : check (drawWord x h) = true)
    (final : g = Fin.last w.length) (away : c.val + 1 < w.length)
    (low : h (gapRun w c) < h (gapRun w g))
    (below : ∀ p : Gap w, p ≠ g → p ≠ c → h (gapRun w p) < h (gapRun w c))
    (smaller : ∀ u : List Junction, drawingSize u < drawingSize w → CompatibleDrawingOrders u)
    (anchors : NestedTerminalCeilingAnchorsWithClearPorts x h g c) :
    ∃ layout : TunnelWallOrder first w.get, RespectsTunnelNesting layout x h :=
  anchors.exists_layout_of_terminal_ceiling order injective (fun {_ _} => stations) checked
    (Or.inl (Or.inl ⟨final, away⟩)) low below smaller

/-- Induction orders the middle columns of two terminal ceilings.
On opposite pages the higher ceiling can enclose the lower one. -/
theorem NestedTerminalCeilingAnchorsInDrawing.exists_layout
    (order : WordDrawingOrder x h) (injective : Function.Injective h)
    (stations : ∀ {s t}, IsStation w s → x s = x t → s = t)
    (checked : check (drawWord x h) = true)
    (long : 1 < w.length)
    (ends : (g = 0 ∧ c = Fin.last w.length) ∨ (c = 0 ∧ g = Fin.last w.length))
    (low : h (gapRun w c) < h (gapRun w g))
    (below : ∀ p : Gap w, p ≠ g → p ≠ c → h (gapRun w p) < h (gapRun w c))
    (smaller : ∀ u : List Junction, drawingSize u < drawingSize w → CompatibleDrawingOrders u)
    (anchors : NestedTerminalCeilingAnchorsInDrawing x h g c) :
    ∃ layout : TunnelWallOrder first w.get, RespectsTunnelNesting layout x h :=
  (anchors.with_clear_ports ends).exists_layout order injective (fun {_ _} => stations)
    checked long ends low below smaller

/-- Every attaching port avoids the retained links on its folded page. -/
def CeilingPortsExposedInDrawing {w : List Junction} (x : WordPoint w → Nat) (h : RunIndex w → Nat)
    (cols : Finset (Gap w)) (roof : Gap w) : Prop :=
  ∀ j k, IncidentCut cols roof j → RetainedCut cols k → j.val % 2 = k.val % 2 →
    GapExposesLink x h (portColumn roof j) k

private theorem CeilingPortsExposedInDrawing.span (order : WordDrawingOrder x h)
    (injective : Function.Injective h)
    (stations : ∀ {s t}, IsStation w s → x s = x t → s = t)
    (checked : check (drawWord x h) = true) (low : h (gapRun w c) < h (gapRun w g))
    (below : ∀ p : Gap w, p ≠ g → p ≠ c → h (gapRun w p) < h (gapRun w c))
    (old : PartialWallOrder first w.get ((Finset.univ.erase g).erase c))
    (nested : ∀ p ∈ (Finset.univ.erase g).erase c, ∀ q ∈ (Finset.univ.erase g).erase c,
      h (gapRun w p) < h (gapRun w q) → GapOverlap x p q →
      InsideTunnel (coordinateInterval old.coord p) (coordinateInterval old.coord q))
    {roof : Gap w} (absent : roof ∉ (Finset.univ.erase g).erase c)
    (turns : EnclosingTurns ((Finset.univ.erase g).erase c) roof w.get)
    (nonempty : ((Finset.univ.erase g).erase c).Nonempty)
    (free : CeilingPortsExposedInDrawing x h ((Finset.univ.erase g).erase c) roof) :
    ∃ l r, SpanAnchorPlacement old roof ((Finset.univ.erase g).erase c) l r := by
  refine (exists_extension_iff_span_anchors old absent turns (fun _ mem => mem) nonempty).mp
    ((outermost_extension_iff_exposed old absent turns).mpr ?_)
  intro j k port kept same a b
  exact exposed_by_gap_geometry order injective (fun {_ _} => stations) checked
    (fun lt => (low.not_gt lt).elim) (fun p pg pc => ⟨(below p pg pc).trans low, below p pg pc⟩)
    old (fun pm qm ov lt => nested _ pm _ qm lt ov) (port_mem port) kept (free j k port kept same) a b

/-- A ceiling can enclose the entire retained order when its ports
are exposed. The lower ceiling can use an anchor on a clear region of
each shared page, or enclose the same retained order when the shared
pages have nested ports. -/
def NestedCeilingsWithExposedOuterPorts {w : List Junction}
    (x : WordPoint w → Nat) (h : RunIndex w → Nat) (g c : Gap w) : Prop :=
  let cols := (Finset.univ.erase g).erase c
  CeilingPortsExposedInDrawing x h cols g ∧
  ((∃ r ∈ cols, CeilingAnchorInDrawing x h cols c r ∧
      ∀ j k, IncidentCut cols c j → IncidentCut cols g k → j.val % 2 = k.val % 2 →
        Rising x h r (portColumn g k) ∨ SeparatedByRetainedRays x h cols r (portColumn g k) ∨
          Rising x h (portColumn g k) (portColumn c j)) ∨
    (CeilingPortsExposedInDrawing x h cols c ∧
      ∀ j k, IncidentCut cols c j → IncidentCut cols g k →
        j.val % 2 ≠ k.val % 2 ∨ Rising x h (portColumn g k) (portColumn c j)))

theorem NestedCeilingsWithExposedOuterPorts.exists_layout_of_terminal_ceiling
    (order : WordDrawingOrder x h) (injective : Function.Injective h)
    (stations : ∀ {s t}, IsStation w s → x s = x t → s = t)
    (checked : check (drawWord x h) = true) (ends : SeparatedTerminalCeilings g c)
    (low : h (gapRun w c) < h (gapRun w g))
    (below : ∀ p : Gap w, p ≠ g → p ≠ c → h (gapRun w p) < h (gapRun w c))
    (smaller : ∀ u : List Junction, drawingSize u < drawingSize w → CompatibleDrawingOrders u)
    (shape : NestedCeilingsWithExposedOuterPorts x h g c) :
    ∃ layout : TunnelWallOrder first w.get, RespectsTunnelNesting layout x h := by
  classical
  let cols := (Finset.univ.erase g).erase c
  have keep {p : Gap w} : p ∈ cols ↔ p ≠ g ∧ p ≠ c := by simp [cols, and_comm]
  have long : 1 < w.length := by
    have bound := g.isLt
    have other := c.isLt
    rcases ends with (⟨_, away⟩ | ⟨_, _, away⟩) | (⟨_, away⟩ | ⟨_, away, _⟩) <;> omega
  have distinct : c ≠ g := fun eq => (lt_irrefl _) (eq ▸ low)
  have nonempty : cols.Nonempty := by
    dsimp only [cols]
    rw [← Finset.card_pos, Finset.card_erase_of_mem (by simp [distinct]),
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
    change 0 < Fintype.card (Fin (w.length + 1)) - 1 - 1
    rw [Fintype.card_fin]
    omega
  obtain ⟨old, nested⟩ := ends.exists_lower_order order injective checked low below smaller first
  have lowAt (p : Gap w) (pm : p ∈ cols) : h (gapRun w p) < h (gapRun w c) :=
    below p (keep.mp pm).1 (keep.mp pm).2
  have lower (p : Gap w) (pg : p ≠ g) (pc : p ≠ c) :
      h (gapRun w p) < h (gapRun w g) ∧ h (gapRun w p) < h (gapRun w c) :=
    ⟨(below p pg pc).trans low, below p pg pc⟩
  have lowNested {p q : Gap w} (pm : p ∈ cols) (qm : q ∈ cols)
      (ov : GapOverlap x p q) (lt : h (gapRun w p) < h (gapRun w q)) := nested _ pm _ qm lt ov
  have keepG : (highestGapContacts x g).erase c ⊆ cols := fun _ pm =>
    keep.mpr ⟨(mem_highestGapContacts.mp (Finset.mem_of_mem_erase pm)).1, (Finset.mem_erase.mp pm).1⟩
  have keepC : (highestGapContacts x c).erase g ⊆ cols := fun _ pm =>
    keep.mpr ⟨(Finset.mem_erase.mp pm).1, (mem_highestGapContacts.mp (Finset.mem_of_mem_erase pm)).1⟩
  obtain ⟨freeG, inner⟩ := shape
  obtain ⟨l, r, outer⟩ := freeG.span order injective (fun {_ _} => stations) checked low below old nested
    (by simp) (enclosing_turns_of_lower_gaps order (by simp) (fun {p} pm => (lowAt p pm).trans low)) nonempty
  have outside : SpanAnchorPlacement old g ((highestGapContacts x g).erase c) l r :=
    { outer with contains := fun i im => outer.contains i (keepG im) }
  rcases inner with ⟨a, am, anchor, clear⟩ | ⟨freeC, apart⟩
  · have place := anchor.realize order injective (fun {_ _} => stations) checked
      (fun lt => (low.not_gt lt).elim) lower old (@lowNested) (by simp) am keepC
      (fun _ pm => Finset.mem_of_mem_erase pm)
    refine exists_layout_of_nested_ceiling_spans_of_clear_ports order ends.separate low below old nested
      outside place.as_span (outer.contains a am) (outer.contains a am) ?_
    intro j k jNew kNew same
    rcases clear j k jNew kNew same with rise | ray | aroundPort
    · exact Or.inr (Or.inr (Or.inl (compare_rising_in_lower_order old lower (@lowNested) rise (port_mem kNew))))
    · exact (ray.realize old lower (@lowNested)).imp_right Or.inl
    · exact Or.inr (Or.inr (Or.inr (compare_rising_in_lower_order old lower (@lowNested) aroundPort (port_mem jNew))))
  · obtain ⟨a, b, span⟩ := freeC.span order injective (fun {_ _} => stations) checked low below old nested
      (by simp) (enclosing_turns_of_lower_gaps order (by simp) (fun {p} => lowAt p)) nonempty
    refine exists_layout_of_nested_ceiling_spans_of_clear_ports order ends.separate low below old nested
      outside { span with contains := fun i im => span.contains i (keepC im) }
      (outer.contains a span.left_mem) (outer.contains b span.right_mem) ?_
    intro j k jNew kNew same
    rcases apart j k jNew kNew with different | aroundPort
    · exact (different same).elim
    · exact Or.inr (Or.inr (Or.inr (compare_rising_in_lower_order old lower (@lowNested) aroundPort (port_mem jNew))))

/-- A checked drawing read in reverse traversal order, with its gaps
carrying the same heights and overlap relation. -/
structure ReversedIndexedDrawing {w : List Junction} (x : WordPoint w → Nat) (h : RunIndex w → Nat) where
  word : List Junction
  coordinates : WordPoint word → Nat
  heights : RunIndex word → Nat
  gaps : Gap w ≃ Gap word
  read : word = reverseWord w
  index : ∀ p, (gaps p).val = w.length - p.val
  level : ∀ p, heights (gapRun word (gaps p)) = h (gapRun w p)
  overlap : ∀ p q, GapOverlap coordinates (gaps p) (gaps q) ↔ GapOverlap x p q
  markerInside : ∀ p (k : Fin w.length), InGap x (markerPoint k) p →
    InGap coordinates (markerPoint (reverseIndex ((congrArg List.length read).trans (reverseWord_length w)) k))
      (gaps p)
  order : WordDrawingOrder coordinates heights
  injective : Function.Injective heights
  checked : check (drawWord coordinates heights) = true

theorem exists_reversed_indexed_drawing (order : WordDrawingOrder x h) (injective : Function.Injective h)
    (checked : check (drawWord x h) = true) : Nonempty (ReversedIndexedDrawing x h) := by
  obtain ⟨head, tail, drawn⟩ := List.exists_cons_of_ne_nil (l := drawWord x h)
    (fun empty => by rw [empty] at checked; contradiction)
  obtain ⟨pre, tip, bound, mirror, coordinates, heights, ord, inj, gaps, points, valid, _, read, _,
    index, pointData, gapData⟩ := exists_indexed_reversal_geometry order injective checked drawn
  refine ⟨⟨word (pre ++ [tip]), coordinates, heights, gaps, read, index, ?_, ?_, ?_, ord, inj, valid⟩⟩
  · intro p
    simpa only [Segment.height, RayFaceAccounting.gapSegment_height] using (gapData p).1
  · intro p q
    exact ((reversed_gap_span_parity p gaps points bound mirror pointData gapData).2.2.2.2 p q).1
  · intro p k through
    have length := (congrArg List.length read).trans (reverseWord_length w)
    have same : markerPoint (reverseIndex length k) = points (markerPoint k) := Fin.ext (by
      simp only [markerPoint, Fin.val_castSucc, Fin.val_succ, reverseIndex_val, (pointData _).1]
      have bound := k.isLt
      omega)
    have markerBound : x (markerPoint k) ≤ bound := through.2.le.trans (gapData p).2.2.1
    rw [same]
    exact (inGap_iff_of_reversal_geometry order injective ord inj gaps bound mirror gapData
      (pointData (markerPoint k)).2 markerBound p).mpr through

theorem ReversedIndexedDrawing.length_eq (reversed : ReversedIndexedDrawing x h) :
    reversed.word.length = w.length := (congrArg List.length reversed.read).trans (reverseWord_length w)

def ReversedIndexedDrawing.junction (reversed : ReversedIndexedDrawing x h) :
    Fin w.length ≃ Fin reversed.word.length := reverseIndex reversed.length_eq

theorem ReversedIndexedDrawing.castSucc_junction (reversed : ReversedIndexedDrawing x h) (k : Fin w.length) :
    (reversed.junction k).castSucc = reversed.gaps k.succ := Fin.ext (by
  simp only [junction, Fin.val_castSucc, reversed.index, Fin.val_succ, reverseIndex_val])

theorem ReversedIndexedDrawing.succ_junction (reversed : ReversedIndexedDrawing x h) (k : Fin w.length) :
    (reversed.junction k).succ = reversed.gaps k.castSucc := Fin.ext (by
  simp only [junction, Fin.val_succ, reversed.index, Fin.val_castSucc, reverseIndex_val]
  have bound := k.isLt
  omega)

theorem ReversedIndexedDrawing.junction_label (reversed : ReversedIndexedDrawing x h) (k : Fin w.length) :
    reversed.word.get (reversed.junction k) = (w.get k).reverseTurn := by
  have index : w.length - 1 - (reversed.junction k).val = k.val := by
    simp only [junction, reverseIndex_val]
    have bound := k.isLt
    omega
  change reversed.word[(reversed.junction k).val] = (w.get k).reverseTurn
  rw [List.getElem_of_eq reversed.read]
  simp only [reverseWord, List.getElem_map, List.getElem_reverse]
  congr 1
  exact congrArg w.get (Fin.ext (by simpa only [List.length_reverse] using index))

theorem ReversedIndexedDrawing.junction_ray (reversed : ReversedIndexedDrawing x h) (k : Fin w.length) :
    (reversed.word.get (reversed.junction k)).switchWalls = (w.get k).switchWalls :=
  (congrArg Junction.switchWalls (reversed.junction_label k)).trans (Junction.switchWalls_reverseTurn _)

theorem ReversedIndexedDrawing.junction_page (reversed : ReversedIndexedDrawing x h) {j k : Fin w.length} :
    (reversed.junction j).val % 2 = (reversed.junction k).val % 2 ↔ j.val % 2 = k.val % 2 := by
  simp only [junction, reverseIndex_val]
  have first := j.isLt
  have second := k.isLt
  omega

theorem ReversedIndexedDrawing.junction_incident (reversed : ReversedIndexedDrawing x h) {g : Gap w}
    {k : Fin w.length} (incident : GapIncident g k) : GapIncident (reversed.gaps g) (reversed.junction k) := by
  unfold GapIncident at incident ⊢
  rw [reversed.castSucc_junction, reversed.succ_junction]
  exact incident.elim (fun eq => Or.inr (congrArg reversed.gaps eq)) (fun eq => Or.inl (congrArg reversed.gaps eq))

theorem ReversedIndexedDrawing.junction_port (reversed : ReversedIndexedDrawing x h) {g : Gap w}
    {k : Fin w.length} (incident : GapIncident g k) :
    portColumn (reversed.gaps g) (reversed.junction k) = reversed.gaps (portColumn g k) := by
  have distinct : k.castSucc ≠ k.succ := by
    intro eq
    have different : k.val = k.val + 1 := congrArg Fin.val eq
    omega
  unfold portColumn
  rw [reversed.castSucc_junction, reversed.succ_junction]
  rcases incident with eq | eq
  · rw [eq]
    simp [Ne.symm distinct]
  · rw [eq]
    simp [distinct]

theorem ReversedIndexedDrawing.junction_ray_end (reversed : ReversedIndexedDrawing x h) (k : Fin w.length)
    (side : Bool) : rayEnd (reversed.junction k) (!side) = reversed.gaps (rayEnd k side) := by
  cases side
  · exact reversed.succ_junction k
  · exact reversed.castSucc_junction k

theorem ReversedIndexedDrawing.drawingSize_eq (reversed : ReversedIndexedDrawing x h) :
    drawingSize reversed.word = drawingSize w := by
  rw [reversed.read]
  simp [drawingSize, reverseWord, List.countP_map, Function.comp_def]

theorem ReversedIndexedDrawing.restore_layout (reversed : ReversedIndexedDrawing x h) {phase : Bool}
    (layout : TunnelWallOrder phase reversed.word.get)
    (nested : RespectsTunnelNesting layout reversed.coordinates reversed.heights) (first : Bool) :
    ∃ restored : TunnelWallOrder first w.get, RespectsTunnelNesting restored x h :=
  exists_layout_of_reversed_nesting reversed.read reversed.gaps reversed.index reversed.level
    (fun a b => (reversed.overlap a b).mpr) layout nested first

theorem ReversedIndexedDrawing.rising (reversed : ReversedIndexedDrawing x h)
    {p q : Gap w} (path : Rising x h p q) :
    Rising reversed.coordinates reversed.heights (reversed.gaps p) (reversed.gaps q) :=
  Relation.TransGen.lift reversed.gaps (fun a b step =>
    ⟨(reversed.overlap a b).mpr step.1, by rw [reversed.level a, reversed.level b]; exact step.2⟩) p q path

theorem ReversedIndexedDrawing.reaches_retained_ceiling (reversed : ReversedIndexedDrawing x h)
    {g q p : Gap w} (reach : ReachesRetainedCeiling x h g q p) :
    ReachesRetainedCeiling reversed.coordinates reversed.heights
      (reversed.gaps g) (reversed.gaps q) (reversed.gaps p) := by
  rcases reach with contact | ⟨a, roof, deleted, contact, path⟩
  · exact Or.inl ((reversed.overlap _ _).mpr contact)
  · exact Or.inr ⟨reversed.gaps a, (fun eq => roof (reversed.gaps.injective eq)), (fun eq => deleted (reversed.gaps.injective eq)),
      (reversed.overlap _ _).mpr contact, reversed.rising path⟩

theorem ReversedIndexedDrawing.exposes_link (reversed : ReversedIndexedDrawing x h)
    {p : Gap w} {k : Fin w.length} (exposed : GapExposesLink x h p k) :
    GapExposesLink reversed.coordinates reversed.heights (reversed.gaps p) (reversed.junction k) := by
  unfold GapExposesLink at exposed ⊢
  rw [reversed.castSucc_junction, reversed.succ_junction]
  rcases exposed with through | ⟨l, r⟩ | ⟨l, r⟩ | ⟨j, far, host, kRay, jRay, opposite, ⟨q, side, up⟩, along, apart⟩
  · exact Or.inl (reversed.markerInside p k through)
  · exact Or.inr (Or.inl ⟨reversed.rising r, reversed.rising l⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨reversed.rising r, reversed.rising l⟩))
  · refine Or.inr (Or.inr (Or.inr ⟨reversed.junction j, !far, !host, (reversed.junction_ray k).trans kRay,
      (reversed.junction_ray j).trans jRay, ?_, ?_, ?_, ?_⟩))
    · intro first
      exact (reverse_ray_end_below reversed.length_eq w.get reversed.word.get reversed.junction_label
          first k kRay far).trans ((opposite _).trans (congrArg Bool.not
            (reverse_ray_end_below reversed.length_eq w.get reversed.word.get reversed.junction_label
              first j jRay host).symm))
    · refine ⟨reversed.gaps q, !side, ?_⟩
      rw [reversed.junction_ray_end]
      exact reversed.rising up
    · rw [reversed.junction_ray_end, reversed.junction_ray_end]
      exact along.imp (congrArg reversed.gaps) reversed.rising
    · have placed := apart.imp (congrArg reversed.gaps) reversed.rising
      simpa only [← reversed.junction_ray_end j (!host)] using placed

theorem ReversedIndexedDrawing.port_separated (reversed : ReversedIndexedDrawing x h)
    {p : Gap w} {k : Fin w.length} (apart : PortSeparatedFromLink x h p k) :
    PortSeparatedFromLink reversed.coordinates reversed.heights (reversed.gaps p) (reversed.junction k) := by
  obtain ⟨j, side, ray, near, l, r⟩ := apart
  refine ⟨reversed.junction j, !side, (reversed.junction_ray j).trans ray, ?_, ?_, ?_⟩
  · rw [reversed.junction_ray_end]
    exact near.imp (congrArg reversed.gaps) reversed.rising
  · rw [reversed.castSucc_junction, reversed.junction_ray_end j (!side)]
    exact r.imp (congrArg reversed.gaps) reversed.rising
  · rw [reversed.succ_junction, reversed.junction_ray_end j (!side)]
    exact l.imp (congrArg reversed.gaps) reversed.rising

theorem ReversedIndexedDrawing.link_regions (reversed : ReversedIndexedDrawing x h)
    {p a : Gap w} {k : Fin w.length} (regions : GapLinkRegionAgreement x h p a k) :
    GapLinkRegionAgreement reversed.coordinates reversed.heights
      (reversed.gaps p) (reversed.gaps a) (reversed.junction k) := by
  unfold GapLinkRegionAgreement at regions ⊢
  rw [reversed.castSucc_junction, reversed.succ_junction]
  rcases regions with ⟨⟨neL, neR⟩, free⟩ | ⟨endL, ownR, aroundR⟩ | ⟨endR, ownL, aroundL⟩
  · refine Or.inl ⟨⟨fun eq => neR (reversed.gaps.injective eq), fun eq => neL (reversed.gaps.injective eq)⟩, ?_⟩
    rcases free with ⟨portFree, anchorFree⟩ | ⟨ray, host⟩ | ⟨l, r⟩ | ⟨l, r⟩
    · exact Or.inl ⟨reversed.exposes_link portFree, reversed.exposes_link anchorFree⟩
    · exact Or.inr (Or.inl ⟨(reversed.junction_ray k).trans ray,
        host.elim (fun l => Or.inr (reversed.rising l)) (fun r => Or.inl (reversed.rising r))⟩)
    · exact Or.inr (Or.inr (Or.inr ⟨reversed.rising l, reversed.rising r⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨reversed.rising l, reversed.rising r⟩))
  · exact Or.inr (Or.inr ⟨congrArg reversed.gaps endL, reversed.rising ownR, reversed.rising aroundR⟩)
  · exact Or.inr (Or.inl ⟨congrArg reversed.gaps endR, reversed.rising ownL, reversed.rising aroundL⟩)

theorem ReversedIndexedDrawing.terminal_anchor (reversed : ReversedIndexedDrawing x h)
    {g q p a : Gap w} {turn : Fin w.length} (anchor : TerminalCeilingAnchor x h g q p turn a) :
    TerminalCeilingAnchor reversed.coordinates reversed.heights (reversed.gaps g) (reversed.gaps q)
      (reversed.gaps p) (reversed.junction turn) (reversed.gaps a) := by
  refine ⟨⟨fun eq => anchor.belowRoof.1 (reversed.gaps.injective eq),
    fun eq => anchor.belowRoof.2.1 (reversed.gaps.injective eq),
    reversed.reaches_retained_ceiling anchor.belowRoof.2.2⟩, reversed.rising anchor.port, ?_, ?_⟩
  · intro i old notTip contact
    obtain ⟨i, rfl⟩ := reversed.gaps.surjective i
    exact (anchor.covers i (old ∘ congrArg reversed.gaps) (notTip ∘ congrArg reversed.gaps)
      ((reversed.overlap _ _).mp contact)).imp (congrArg reversed.gaps) reversed.rising
  · intro k old page
    obtain ⟨k, rfl⟩ := reversed.junction.surjective k
    rcases anchor.links k (fun eq => old (congrArg reversed.junction eq)) (reversed.junction_page.mp page) with
      ⟨incident, bands⟩ | ⟨awayL, awayR, agree⟩
    · refine Or.inl ⟨reversed.junction_incident incident, ?_⟩
      · rw [reversed.junction_port incident]
        exact bands.imp reversed.rising reversed.rising
    · refine Or.inr ⟨?_, ?_, reversed.link_regions agree⟩
      · rw [reversed.castSucc_junction]
        exact fun eq => awayR (reversed.gaps.injective eq)
      · rw [reversed.succ_junction]
        exact fun eq => awayL (reversed.gaps.injective eq)

theorem ReversedIndexedDrawing.terminal_clear_ports (reversed : ReversedIndexedDrawing x h)
    {g p : Gap w} {turn : Fin w.length} (clear : TerminalCeilingClearPorts x h g p turn) :
    TerminalCeilingClearPorts reversed.coordinates reversed.heights
      (reversed.gaps g) (reversed.gaps p) (reversed.junction turn) := by
  intro j old page
  obtain ⟨k, rfl⟩ := reversed.junction.surjective j
  rw [reversed.castSucc_junction, reversed.succ_junction, reversed.junction_label]
  rcases clear k (fun eq => old (congrArg reversed.junction eq)) (reversed.junction_page.mp page) with
    ⟨atLeft, east, path⟩ | ⟨atRight, west, path⟩ | ⟨awayL, awayR, free⟩
  · exact Or.inr (Or.inl ⟨congrArg reversed.gaps atLeft, by rw [east]; rfl, reversed.rising path⟩)
  · exact Or.inl ⟨congrArg reversed.gaps atRight, by rw [west]; rfl, reversed.rising path⟩
  · exact Or.inr (Or.inr ⟨fun eq => awayR (reversed.gaps.injective eq),
      fun eq => awayL (reversed.gaps.injective eq), free.imp reversed.port_separated reversed.exposes_link⟩)

theorem ReversedIndexedDrawing.terminal_slots (reversed : ReversedIndexedDrawing x h)
    {g q p : Gap w} {turn : Fin w.length} (slots : TerminalCeilingSlots x h g q p turn) :
    TerminalCeilingSlots reversed.coordinates reversed.heights
      (reversed.gaps g) (reversed.gaps q) (reversed.gaps p) (reversed.junction turn) := by
  refine ⟨?_, reversed.terminal_clear_ports slots.bands, ?_⟩
  · intro i roof tip reaches
    obtain ⟨i, rfl⟩ := reversed.gaps.surjective i
    apply reversed.reaches_retained_ceiling
    exact slots.reaches i (roof ∘ congrArg reversed.gaps) (tip ∘ congrArg reversed.gaps)
      (reaches.imp (fun eq => reversed.gaps.injective eq) ((reversed.overlap i q).mp))
  · intro j old page awayL awayR
    obtain ⟨k, rfl⟩ := reversed.junction.surjective j
    rw [reversed.castSucc_junction] at awayL
    rw [reversed.succ_junction] at awayR
    rcases slots.roofLinks k (fun eq => old (congrArg reversed.junction eq)) (reversed.junction_page.mp page)
      (awayR ∘ congrArg reversed.gaps) (awayL ∘ congrArg reversed.gaps) with
      ⟨reachL, reachR⟩ | ⟨r, retained, incident, samePage, free⟩
    · rw [reversed.castSucc_junction, reversed.succ_junction]
      exact Or.inl ⟨reversed.reaches_retained_ceiling reachR, reversed.reaches_retained_ceiling reachL⟩
    · refine Or.inr ⟨reversed.junction r, fun eq => retained (reversed.junction.injective eq),
        reversed.junction_incident incident, reversed.junction_page.mpr samePage, ?_⟩
      rw [reversed.junction_port incident]
      exact free.imp reversed.port_separated reversed.exposes_link

theorem ReversedIndexedDrawing.terminal_placement (reversed : ReversedIndexedDrawing x h)
    {g q p : Gap w} {turn : Fin w.length} (placement : TerminalCeilingPlacementAt x h g q p turn) :
    TerminalCeilingPlacementAt reversed.coordinates reversed.heights
      (reversed.gaps g) (reversed.gaps q) (reversed.gaps p) (reversed.junction turn) := by
  rcases placement with slots | ⟨reach, contacts⟩ | ⟨anchor, fit⟩
  · exact Or.inl (reversed.terminal_slots slots)
  · refine Or.inr (Or.inl ⟨reversed.reaches_retained_ceiling reach, ?_⟩)
    intro i roof tip port touch
    obtain ⟨i, rfl⟩ := reversed.gaps.surjective i
    exact reversed.rising (contacts i (roof ∘ congrArg reversed.gaps) (tip ∘ congrArg reversed.gaps)
      (port ∘ congrArg reversed.gaps) ((reversed.overlap i q).mp touch))
  · exact Or.inr (Or.inr ⟨reversed.gaps anchor, reversed.terminal_anchor fit⟩)

/-- A final ceiling with an attachment beneath the highest roof can be
restored after shortening the drawing. An initial roof may extend away
from its downward turn before removing the lower ceiling. -/
theorem TerminalCeilingPlacement.exists_layout_below_highest_of_final
    {g : Gap w} {turn : Fin w.length}
    (placement : TerminalCeilingPlacement x h g turn) (order : WordDrawingOrder x h)
    (injective : Function.Injective h) (checked : check (drawWord x h) = true)
    (terminal : turn.succ = Fin.last w.length) (separate : turn.castSucc ≠ g)
    (high : h (gapRun w turn.succ) < h (gapRun w g))
    (lower : ∀ i : Gap w, i ≠ g → i ≠ turn.succ → h (gapRun w i) < h (gapRun w turn.succ))
    (smaller : ∀ u, drawingSize u < drawingSize w → CompatibleDrawingOrders u) (first : Bool) :
    ∃ layout : TunnelWallOrder first w.get, RespectsTunnelNesting layout x h := by
  by_cases start : g = 0
  · subst g
    exact placement.exists_layout_below_highest_initial order injective checked terminal separate high lower smaller first
  · have interior : 0 < g.val ∧ g.val < w.length := by
      refine ⟨Nat.pos_of_ne_zero (fun eq => start (Fin.ext eq)), ?_⟩
      refine lt_of_le_of_ne (Nat.le_of_lt_succ g.isLt) (fun eq => ?_)
      have same := terminal.trans (Fin.ext eq).symm
      exact (lt_irrefl _) (same ▸ high)
    have stations {s t} := drawWord_stations_separate_of_check order checked (s := s) (t := t)
    have shape := TerminalBeneathCeiling.of_interior_highest_of_placement order injective
      (fun {_ _} => stations) checked interior terminal separate high lower placement
    exact shape.exists_layout order injective checked high lower smaller first

private theorem exists_layout_of_reversed_initial_placement
    {g : Gap w} {turn : Fin w.length}
    (order : WordDrawingOrder x h) (injective : Function.Injective h) (checked : check (drawWord x h) = true)
    (initial : turn.castSucc = 0) (separate : turn.succ ≠ g)
    (high : h (gapRun w turn.castSucc) < h (gapRun w g))
    (lower : ∀ i : Gap w, i ≠ g → i ≠ turn.castSucc → h (gapRun w i) < h (gapRun w turn.castSucc))
    (place : ∀ back : ReversedIndexedDrawing x h,
      TerminalCeilingPlacement back.coordinates back.heights (back.gaps g) (back.junction turn))
    (smaller : ∀ u, drawingSize u < drawingSize w → CompatibleDrawingOrders u) (first : Bool) :
    ∃ layout : TunnelWallOrder first w.get, RespectsTunnelNesting layout x h := by
  obtain ⟨back⟩ := exists_reversed_indexed_drawing order injective checked
  have tip := back.succ_junction turn
  have terminal : (back.junction turn).succ = Fin.last back.word.length :=
    Fin.ext (by rw [tip, back.index, initial]; simp [back.length_eq])
  have away : (back.junction turn).castSucc ≠ back.gaps g := by
    rw [back.castSucc_junction]
    exact fun eq => separate (back.gaps.injective eq)
  have below (i : Gap back.word) (roof : i ≠ back.gaps g) (retained : i ≠ (back.junction turn).succ) :
      back.heights (gapRun back.word i) < back.heights (gapRun back.word (back.junction turn).succ) := by
    obtain ⟨p, rfl⟩ := back.gaps.surjective i
    rw [tip, back.level, back.level]
    exact lower p (roof ∘ congrArg back.gaps) (by rw [tip] at retained; exact retained ∘ congrArg back.gaps)
  obtain ⟨layout, nested⟩ := (place back).exists_layout_below_highest_of_final back.order back.injective
    back.checked terminal away (by rwa [tip, back.level, back.level]) below
    (fun u lt => smaller u (lt.trans_eq back.drawingSize_eq)) first
  exact back.restore_layout layout nested first

/-- Initial ceilings admit the same slot and anchor placements as final
ceilings, with the two incident gaps exchanged. -/
theorem InitialTerminalCeilingPlacement.exists_layout {g : Gap w} {turn : Fin w.length}
    (placement : InitialTerminalCeilingPlacement x h g turn)
    (order : WordDrawingOrder x h) (injective : Function.Injective h) (checked : check (drawWord x h) = true)
    (initial : turn.castSucc = 0) (separate : turn.succ ≠ g)
    (high : h (gapRun w turn.castSucc) < h (gapRun w g))
    (lower : ∀ i : Gap w, i ≠ g → i ≠ turn.castSucc → h (gapRun w i) < h (gapRun w turn.castSucc))
    (smaller : ∀ u, drawingSize u < drawingSize w → CompatibleDrawingOrders u) (first : Bool) :
    ∃ layout : TunnelWallOrder first w.get, RespectsTunnelNesting layout x h := by
  apply exists_layout_of_reversed_initial_placement order injective checked initial separate high lower _ smaller first
  intro back
  unfold TerminalCeilingPlacement
  rw [back.succ_junction, back.castSucc_junction]
  exact back.terminal_placement placement

/-- The port of an initial ceiling may reach the roof through retained
rising overlaps. All other lower contacts fit inside the port. -/
theorem exists_layout_of_initial_ceiling_reaching_roof {g : Gap w} {turn : Fin w.length}
    (order : WordDrawingOrder x h) (injective : Function.Injective h) (checked : check (drawWord x h) = true)
    (initial : turn.castSucc = 0) (separate : turn.succ ≠ g)
    (high : h (gapRun w turn.castSucc) < h (gapRun w g))
    (lower : ∀ i : Gap w, i ≠ g → i ≠ turn.castSucc → h (gapRun w i) < h (gapRun w turn.castSucc))
    (reach : ReachesRetainedCeiling x h g turn.castSucc turn.succ)
    (contacts : ∀ i : Gap w, i ≠ g → i ≠ turn.castSucc → i ≠ turn.succ →
      GapOverlap x i turn.castSucc → Rising x h i turn.succ)
    (smaller : ∀ u, drawingSize u < drawingSize w → CompatibleDrawingOrders u) (first : Bool) :
    ∃ layout : TunnelWallOrder first w.get, RespectsTunnelNesting layout x h :=
  InitialTerminalCeilingPlacement.exists_layout (Or.inr (Or.inl ⟨reach, contacts⟩))
    order injective checked initial separate high lower smaller first

/-- Two singleton runs have compatible anchors. The roof is locally
highest and the lower ceiling is locally highest among the other runs.
One of the ceilings is terminal so that pruning gives the retained order. -/
def RaisableCeilingAnchors {w : List Junction} (x : WordPoint w → Nat) (h : RunIndex w → Nat) : Prop :=
  ∃ g c : Gap w, SeparatedTerminalCeilings g c ∧
    (∀ p : Gap w, gapRun w p = gapRun w g → p = g) ∧
    (∀ p : Gap w, gapRun w p = gapRun w c → p = c) ∧
    (∀ p t, RunContains x g t → RunContains x p t → h (gapRun w p) ≤ h (gapRun w g)) ∧
    (∀ p t, RunContains x c t → RunContains x p t → p ≠ g → h (gapRun w p) ≤ h (gapRun w c)) ∧
    ((¬ GapOverlap x g c ∧ DisjointCeilingAnchorsInDrawing x h g c) ∨
      NestedTerminalCeilingAnchorsWithClearPorts x h g c ∨
      NestedCeilingsWithExposedOuterPorts x h g c ∨
      (∃ turn : Fin w.length, turn.succ = c ∧ c = Fin.last w.length ∧
        (TerminalCeilingPlacement x h g turn ∨
          ((GapOverlap x g c ∨ InitialRoofReaches x g c) ∧
            ∀ i : Gap w, i ≠ g → i ≠ c → i ≠ turn.castSucc → GapOverlap x i c →
              Rising x h i turn.castSucc))) ∨
      ∃ turn : Fin w.length, turn.castSucc = c ∧ c = 0 ∧
        (((GapOverlap x g c ∨ FinalRoofReaches x g c) ∧
          ∀ i : Gap w, i ≠ g → i ≠ c → i ≠ turn.succ → GapOverlap x i c → Rising x h i turn.succ) ∨
          InitialTerminalCeilingPlacement x h g turn))

private theorem rising_iff_of_same_run_height_order {hs : RunIndex w → Nat}
    (same : SameRunHeightOrder x h hs) (order : WordDrawingOrder x h) (p q : Gap w) :
    Rising x h p q ↔ Rising x hs p q := by
  have step {a b : Gap w} : RisingOverlap x h a b ↔ RisingOverlap x hs a b :=
    and_congr_right fun overlap => same.on_gap_overlap order overlap
  exact ⟨Relation.TransGen.lift id (fun _ _ edge => step.mp edge) _ _,
    Relation.TransGen.lift id (fun _ _ edge => step.mpr edge) _ _⟩

private theorem TerminalCeilingPlacementAt.of_same_run_height_order {hs : RunIndex w → Nat}
    (same : SameRunHeightOrder x h hs) (order : WordDrawingOrder x h) {g q p : Gap w} {turn : Fin w.length}
    (placement : TerminalCeilingPlacementAt x h g q p turn) : TerminalCeilingPlacementAt x hs g q p turn := by
  have rises := rising_iff_of_same_run_height_order same order
  rcases placement with slots | aroundPort | ⟨a, anchor⟩
  · refine Or.inl ⟨?_, ?_, ?_⟩
    · simpa only [ReachesRetainedCeiling, ← rises] using slots.reaches
    · simpa only [TerminalCeilingClearPorts, PortSeparatedFromLink, GapExposesLink,
        RaySideExposure, ← rises] using slots.bands
    · simpa only [ReachesRetainedCeiling, PortSeparatedFromLink, GapExposesLink, RaySideExposure,
        ← rises] using slots.roofLinks
  · exact Or.inr (Or.inl (by simpa only [ReachesRetainedCeiling, ← rises] using aroundPort))
  · exact Or.inr (Or.inr ⟨a, ⟨by simpa only [ReachesRetainedCeiling, ← rises] using anchor.belowRoof,
      (rises _ _).mp anchor.port, by simpa only [← rises] using anchor.covers,
      by simpa only [TerminalCeilingAnchorLinks, GapLinkRegionAgreement, GapExposesLink, RaySideExposure, ← rises] using anchor.links⟩⟩)

/-- Raise the pair above the other runs, order the retained
tunnels by pruning, and then attach the two ceilings. -/
theorem RaisableCeilingAnchors.exists_layout
    (shape : RaisableCeilingAnchors x h) (order : WordDrawingOrder x h)
    (injective : Function.Injective h)
    (stations : ∀ {s t}, IsStation w s → x s = x t → s = t)
    (checked : check (drawWord x h) = true)
    (smaller : ∀ u : List Junction, drawingSize u < drawingSize w → CompatibleDrawingOrders u) :
    ∃ layout : TunnelWallOrder first w.get, RespectsTunnelNesting layout x h := by
  obtain ⟨g, c, ends, roofOnly, lowerOnly, roofMaximal, lowerMaximal, anchors⟩ := shape
  have distinct : g ≠ c := by
    rcases ends with (⟨rfl, away⟩ | ⟨rfl, _, away⟩) | (⟨rfl, away⟩ | ⟨rfl, away, _⟩) <;>
      intro eq <;> have same := congrArg Fin.val eq <;>
      simp only [Fin.val_last, Fin.val_zero] at same <;> omega
  obtain ⟨mid, midInj, roofOrder, fixedRoof, top⟩ :=
    exists_highest_run_height_fixing_other_runs injective g roofMaximal
  have midBelow (p : Gap w) (ne : p ≠ g) : mid (gapRun w p) < mid (gapRun w g) :=
    top p (fun eq => ne (roofOnly p eq))
  have midFixed (p : Gap w) (ne : p ≠ g) : mid (gapRun w p) = h (gapRun w p) :=
    fixedRoof _ (fun eq => ne (roofOnly p eq))
  obtain ⟨hs, inj, lowerOrder, fixed, level⟩ :=
    exists_run_height_just_below midInj c (midBelow c distinct.symm) (by
      intro p t atC atP low
      have ne : p ≠ g := fun eq => (lt_irrefl _) (eq ▸ low)
      rw [midFixed p ne, midFixed c distinct.symm]
      exact lowerMaximal p t atC atP ne)
  have same : SameRunHeightOrder x h hs :=
    fun _ _ _ atA atB => (roofOrder atA atB).trans (lowerOrder atA atB)
  have fixedAt (p : Gap w) (ne : p ≠ c) : hs (gapRun w p) = 2 * mid (gapRun w p) :=
    fixed _ (fun eq => ne (lowerOnly p eq))
  have raisedLow : hs (gapRun w c) < hs (gapRun w g) := by
    have old := midBelow c distinct.symm
    rw [level, fixedAt g distinct]
    omega
  have below (p : Gap w) (pg : p ≠ g) (pc : p ≠ c) : hs (gapRun w p) < hs (gapRun w c) := by
    have old := midBelow p pg
    rw [level, fixedAt p pc]
    omega
  let ord := same.drawingOrder order
  have valid := same.check order injective inj (fun {_ _} => stations) checked
  have rises := rising_iff_of_same_run_height_order same order
  obtain ⟨layout, nested⟩ : ∃ layout : TunnelWallOrder first w.get, RespectsTunnelNesting layout x hs := by
    rcases anchors with ⟨apart, disjoint⟩ | enclosed | exposed | ⟨turn, rfl, terminal, fits⟩ |
      ⟨turn, rfl, terminal, fits⟩
    · obtain ⟨old, lowerOrder⟩ := ends.exists_lower_order ord inj valid raisedLow below smaller first
      have moved : DisjointCeilingAnchorsInDrawing x hs g c := by
        simpa only [DisjointCeilingAnchorsInDrawing, CeilingAnchorInDrawing,
          SeparatedByRetainedRays, SeparatedByRetainedRay, GapLinkRegionAgreement,
          GapExposesLink, RaySideExposure, ← rises] using disjoint
      apply exists_layout_of_disjoint_ceiling_anchors ord apart raisedLow below
      exact moved.realize ord inj (fun {_ _} => stations) valid apart
        (fun p pg pc => ⟨(below p pg pc).trans raisedLow, below p pg pc⟩)
        old (fun pm sm ov lt => lowerOrder _ pm _ sm lt ov)
    · have moved : NestedTerminalCeilingAnchorsWithClearPorts x hs g c := by
        simpa only [NestedTerminalCeilingAnchorsWithClearPorts, CeilingAnchorInDrawing,
          SeparatedByRetainedRays, SeparatedByRetainedRay, GapLinkRegionAgreement,
          GapExposesLink, RaySideExposure, ← rises] using enclosed
      exact moved.exists_layout_of_terminal_ceiling ord inj (fun {_ _} => stations) valid
        ends raisedLow below smaller
    · have moved : NestedCeilingsWithExposedOuterPorts x hs g c := by
        simpa only [NestedCeilingsWithExposedOuterPorts, CeilingPortsExposedInDrawing, CeilingAnchorInDrawing,
          SeparatedByRetainedRays, SeparatedByRetainedRay, GapLinkRegionAgreement,
          GapExposesLink, RaySideExposure, ← rises] using exposed
      exact moved.exists_layout_of_terminal_ceiling ord inj (fun {_ _} => stations) valid
        ends raisedLow below smaller
    · have port : turn.castSucc ≠ g := fun eq => (ends.separate turn).1 ⟨eq, rfl⟩
      rcases fits with fits | ⟨reach, contacts⟩
      · have moved : TerminalCeilingPlacement x hs g turn :=
          TerminalCeilingPlacementAt.of_same_run_height_order same order fits
        exact moved.exists_layout_below_highest_of_final ord inj valid terminal port raisedLow below smaller first
      · apply exists_layout_below_highest_of_final_port_contacts ord inj valid terminal port
          raisedLow below reach _ smaller first
        simpa only [← rises] using contacts
    · have port : turn.succ ≠ g := fun eq => (ends.separate turn).2 ⟨rfl, eq⟩
      rcases fits with ⟨reach, contacts⟩ | placement
      · apply exists_layout_below_highest_of_initial_port_contacts ord inj valid terminal port
          raisedLow below reach _ smaller first
        simpa only [← rises] using contacts
      · have moved : InitialTerminalCeilingPlacement x hs g turn :=
          TerminalCeilingPlacementAt.of_same_run_height_order same order placement
        exact moved.exists_layout ord inj valid terminal port raisedLow below smaller first
  exact ⟨layout, fun a b lt overlap => nested a b ((same.on_gap_overlap order overlap).mp lt) overlap⟩

/-- A pair of terminal ceilings can use the anchor repair after reading
the drawing from its other end. -/
def ReversedRaisableCeilingAnchors (x : WordPoint w → Nat) (h : RunIndex w → Nat) : Prop :=
  ∃ reversed : ReversedIndexedDrawing x h, RaisableCeilingAnchors reversed.coordinates reversed.heights

theorem ReversedRaisableCeilingAnchors.exists_layout (shape : ReversedRaisableCeilingAnchors x h)
    (smaller : ∀ u : List Junction, drawingSize u < drawingSize w → CompatibleDrawingOrders u) (first : Bool) :
    ∃ layout : TunnelWallOrder first w.get, RespectsTunnelNesting layout x h := by
  obtain ⟨reversed, anchors⟩ := shape
  have stations {s t} := drawWord_stations_separate_of_check reversed.order reversed.checked (s := s) (t := t)
  obtain ⟨layout, nested⟩ := anchors.exists_layout (first := first) reversed.order reversed.injective
    (fun {_ _} => stations) reversed.checked (fun u lt => smaller u (lt.trans_eq reversed.drawingSize_eq))
  exact reversed.restore_layout layout nested first

/-- A retained gap is locally highest when no other retained gap that
overlaps it is higher. -/
def RetainedGapLocalMaximum (x : WordPoint w → Nat) (h : RunIndex w → Nat) (g q a : Gap w) : Prop :=
  a ≠ g ∧ a ≠ q ∧ ∀ i : Gap w, i ≠ g → i ≠ q → GapOverlap x a i → h (gapRun w i) ≤ h (gapRun w a)

/-- Every retained gap either is a local maximum or reaches one along
rising overlaps. -/
theorem exists_rising_to_retained_local_maximum {g q i : Gap w} (roof : i ≠ g) (tip : i ≠ q) :
    ∃ a, RetainedGapLocalMaximum x h g q a ∧ (i = a ∨ Rising x h i a) := by
  classical
  let candidates := Finset.univ.filter fun a : Gap w => a ≠ g ∧ a ≠ q ∧ (i = a ∨ Rising x h i a)
  have member (a : Gap w) : a ∈ candidates ↔ a ≠ g ∧ a ≠ q ∧ (i = a ∨ Rising x h i a) := by
    simp [candidates]
  obtain ⟨a, chosen, maximal⟩ := Finset.exists_max_image candidates (fun a => h (gapRun w a))
    ⟨i, (member i).mpr ⟨roof, tip, Or.inl rfl⟩⟩
  obtain ⟨oldRoof, oldTip, path⟩ := (member a).mp chosen
  refine ⟨a, ⟨oldRoof, oldTip, ?_⟩, path⟩
  intro j retainedRoof retainedTip overlap
  by_contra no
  have rises : RisingOverlap x h a j := ⟨overlap, Nat.lt_of_not_ge no⟩
  have next : Rising x h i j := path.elim (fun eq => eq.symm ▸ Relation.TransGen.single rises)
    (fun walk => Relation.TransGen.tail walk rises)
  exact no (maximal j ((member j).mpr ⟨retainedRoof, retainedTip, Or.inr next⟩))

/-- One contact below the terminal ceiling can climb to a locally
highest retained gap other than the attaching port. -/
def TerminalContactHasOtherMaximum (x : WordPoint w → Nat) (h : RunIndex w → Nat) (g q p : Gap w) : Prop :=
  ∃ i : Gap w, i ≠ g ∧ i ≠ q ∧ i ≠ p ∧ GapOverlap x i q ∧ ¬ Rising x h i p ∧
    ∃ a, a ≠ p ∧ RetainedGapLocalMaximum x h g q a ∧ (i = a ∨ Rising x h i a)

private theorem terminalContactHasOtherMaximum_of_not_all_rise {g q p : Gap w}
    (fails : ¬ ∀ i : Gap w, i ≠ g → i ≠ q → i ≠ p → GapOverlap x i q → Rising x h i p) :
    TerminalContactHasOtherMaximum x h g q p := by
  classical
  push Not at fails
  obtain ⟨i, roof, tip, port, overlap, noPath⟩ := fails
  obtain ⟨a, maximum, path⟩ := exists_rising_to_retained_local_maximum (x := x) (h := h) roof tip
  refine ⟨i, roof, tip, port, overlap, noPath, a, ?_, maximum, path⟩
  intro eq
  subst a
  exact path.elim port noPath

/-- Either terminal attaching port that can reach the roof needs a
contact rising to another retained local maximum. This is the case
left after testing placement immediately around the port. -/
def TerminalPortObstruction (x : WordPoint w → Nat) (h : RunIndex w → Nat) (g q : Gap w) : Prop :=
  (∀ t : Fin w.length, t.succ = q → q = Fin.last w.length → t.castSucc ≠ g →
    ((GapOverlap x g q ∨ InitialRoofReaches x g q) ∨ ReachesRetainedCeiling x h g q t.castSucc) →
    TerminalContactHasOtherMaximum x h g q t.castSucc) ∧
  (∀ t : Fin w.length, t.castSucc = q → q = 0 → t.succ ≠ g →
    ((GapOverlap x g q ∨ FinalRoofReaches x g q) ∨ ReachesRetainedCeiling x h g q t.succ) →
    TerminalContactHasOtherMaximum x h g q t.succ)

/-- If a terminal port reaches the highest roof and every lower contact
rises to that port, prune and restore the lower ceiling around it. A
failure of this test supplies another local maximum in the retained drawing. -/
theorem exists_layout_or_terminal_port_obstruction {g q : Gap w}
    (order : WordDrawingOrder x h) (injective : Function.Injective h) (checked : check (drawWord x h) = true)
    (high : h (gapRun w q) < h (gapRun w g))
    (lower : ∀ i : Gap w, i ≠ g → i ≠ q → h (gapRun w i) < h (gapRun w q))
    (smaller : ∀ u, drawingSize u < drawingSize w → CompatibleDrawingOrders u) (first : Bool) :
    (∃ layout : TunnelWallOrder first w.get, RespectsTunnelNesting layout x h) ∨ TerminalPortObstruction x h g q := by
  classical
  by_cases works : ∃ layout : TunnelWallOrder first w.get, RespectsTunnelNesting layout x h
  · exact Or.inl works
  refine Or.inr ⟨?_, ?_⟩
  · intro turn atTip terminal away reaches
    subst q
    apply terminalContactHasOtherMaximum_of_not_all_rise
    intro rises
    apply works
    rcases reaches with span | path
    · exact exists_layout_below_highest_of_final_port_contacts order injective checked terminal away
        high lower span rises smaller first
    · exact TerminalCeilingPlacement.exists_layout_below_highest_of_final (Or.inr (Or.inl ⟨path, rises⟩))
        order injective checked terminal away high lower smaller first
  · intro turn atTip terminal away reaches
    subst q
    apply terminalContactHasOtherMaximum_of_not_all_rise
    intro rises
    apply works
    rcases reaches with span | path
    · exact exists_layout_below_highest_of_initial_port_contacts order injective checked terminal away
        high lower span rises smaller first
    · exact exists_layout_of_initial_ceiling_reaching_roof order injective checked terminal away high lower
        path rises smaller first

/-- The attaching port or an overlap contact can climb to this retained
local maximum. -/
def TerminalContactMaximum (x : WordPoint w → Nat) (h : RunIndex w → Nat) (g q p a : Gap w) : Prop :=
  RetainedGapLocalMaximum x h g q a ∧
    ∃ i : Gap w, i ≠ g ∧ i ≠ q ∧ (i = p ∨ GapOverlap x i q) ∧ (i = a ∨ Rising x h i a)

/-- Connector clearance puts a lower gap through a roof turn below
the port of that turn. -/
theorem rising_to_roof_port_of_through_turn (order : WordDrawingOrder x h) (injective : Function.Injective h)
    (checked : check (drawWord x h) = true) {g a : Gap w} {k : Fin w.length}
    (top : ∀ i : Gap w, i ≠ g → h (gapRun w i) < h (gapRun w g)) (anchorRoof : a ≠ g)
    (incident : GapIncident g k) (through : InGap x (markerPoint k) a) :
    Rising x h a (portColumn g k) := by
  have stations {s t} := drawWord_stations_separate_of_check order checked (s := s) (t := t)
  have clear := (simpleCenterline_drawWord_iff_of_order order injective (fun {_ _} => stations)).mp
    (geometryValid_of_check checked).1
  obtain ⟨west, east⟩ := highest_column_incident_turns order top
  rcases incident with atLeft | atRight
  · have outside := height_outside_turn_of_through order injective (fun {_ _} => stations)
      clear (by rw [east k atLeft.symm]; rfl) through
    have below : h (gapRun w a) < h (gapRun w k.succ) :=
      outside.elim (fun hi => ((top a anchorRoof).not_gt (atLeft.symm ▸ hi.1)).elim) And.right
    rw [atLeft, show portColumn k.castSucc k = k.succ by simp [portColumn]]
    exact .single ⟨gap_overlap_at_end through (order.gaps k.succ) (Or.inl rfl), below⟩
  · have outside := height_outside_turn_of_through order injective (fun {_ _} => stations)
      clear (by rw [west k atRight.symm]; rfl) through
    have below : h (gapRun w a) < h (gapRun w k.castSucc) :=
      outside.elim (fun hi => ((top a anchorRoof).not_gt (atRight.symm ▸ hi.2)).elim) And.left
    rw [atRight, show portColumn k.succ k = k.castSucc by
      simp [portColumn, (Fin.castSucc_lt_succ (i := k)).ne]]
    exact .single ⟨gap_overlap_at_end through (order.gaps k.castSucc) (Or.inr rfl), below⟩

/-- Station positions can certify the links for an intermediate anchor.
At a roof turn the anchor passes under the connector or the roof port
lies inside the attaching port. Elsewhere both gaps pass the station. -/
theorem TerminalCeilingAnchorLinks.of_turn_stations
    (order : WordDrawingOrder x h) (injective : Function.Injective h)
    (checked : check (drawWord x h) = true) {g p a : Gap w} {turn : Fin w.length}
    (top : ∀ i : Gap w, i ≠ g → h (gapRun w i) < h (gapRun w g)) (anchorRoof : a ≠ g)
    (stations : ∀ k : Fin w.length, k ≠ turn → k.val % 2 = turn.val % 2 →
      (GapIncident g k → InGap x (markerPoint k) a ∨ Rising x h (portColumn g k) p) ∧
      (¬ GapIncident g k → InGap x (markerPoint k) p ∧ InGap x (markerPoint k) a)) :
    TerminalCeilingAnchorLinks x h g p a turn := by
  classical
  intro k old page
  specialize stations k old page
  by_cases incident : GapIncident g k
  · exact Or.inl ⟨incident, (stations.1 incident).imp
      (rising_to_roof_port_of_through_turn order injective checked top anchorRoof incident) id⟩
  · obtain ⟨throughPort, throughAnchor⟩ := stations.2 incident
    have away : ¬ GapIncident a k := by
      intro atAnchor
      rcases marker_at_end_of_incident_gap (x := x) atAnchor with left | right
      · exact throughAnchor.1.ne left.symm
      · exact throughAnchor.2.ne right
    exact Or.inr ⟨fun eq => incident (Or.inl eq.symm), fun eq => incident (Or.inr eq.symm),
      Or.inl ⟨⟨fun eq => away (Or.inl eq), fun eq => away (Or.inr eq)⟩,
        Or.inl ⟨Or.inl throughPort, Or.inl throughAnchor⟩⟩⟩

/-- A unique maximum reached by the port and ceiling contacts supplies
all the containment paths for an intermediate anchor. -/
theorem TerminalCeilingAnchor.of_unique_contact_maximum {g q p a : Gap w} {turn : Fin w.length}
    (portRoof : p ≠ g) (portTip : p ≠ q) (portAnchor : p ≠ a)
    (anchorRoof : a ≠ g) (anchorTip : a ≠ q)
    (reaches : ReachesRetainedCeiling x h g q a)
    (links : TerminalCeilingAnchorLinks x h g p a turn)
    (unique : ∀ b : Gap w, TerminalContactMaximum x h g q p b → b = a) :
    TerminalCeilingAnchor x h g q p turn a := by
  have paths (i : Gap w) (roof : i ≠ g) (tip : i ≠ q) (contact : i = p ∨ GapOverlap x i q) :
      i = a ∨ Rising x h i a := by
    obtain ⟨b, maximal, path⟩ := exists_rising_to_retained_local_maximum (x := x) (h := h) roof tip
    exact unique b ⟨maximal, i, roof, tip, contact, path⟩ ▸ path
  exact ⟨⟨anchorRoof, anchorTip, reaches⟩, (paths p portRoof portTip (Or.inl rfl)).resolve_left portAnchor,
    fun i roof tip overlap => paths i roof tip (Or.inr overlap), links⟩

/-- If the lower terminal ceiling cannot be restored around a retained
anchor satisfying the roof and link conditions, a contact reaches some
other retained local maximum. -/
def TerminalAnchorObstruction (x : WordPoint w → Nat) (h : RunIndex w → Nat) (g q : Gap w) : Prop :=
  (∀ t : Fin w.length, t.succ = q → q = Fin.last w.length → t.castSucc ≠ g →
    ∀ a : Gap w, a ≠ g → a ≠ q → t.castSucc ≠ a → ReachesRetainedCeiling x h g q a →
      TerminalCeilingAnchorLinks x h g t.castSucc a t →
      ∃ b, b ≠ a ∧ TerminalContactMaximum x h g q t.castSucc b) ∧
  (∀ t : Fin w.length, t.castSucc = q → q = 0 → t.succ ≠ g →
    ∀ a : Gap w, a ≠ g → a ≠ q → t.succ ≠ a → ReachesRetainedCeiling x h g q a →
      TerminalCeilingAnchorLinks x h g t.succ a t →
      ∃ b, b ≠ a ∧ TerminalContactMaximum x h g q t.succ b)

theorem exists_layout_or_terminal_anchor_obstruction {g q : Gap w}
    (order : WordDrawingOrder x h) (injective : Function.Injective h) (checked : check (drawWord x h) = true)
    (high : h (gapRun w q) < h (gapRun w g))
    (lower : ∀ i : Gap w, i ≠ g → i ≠ q → h (gapRun w i) < h (gapRun w q))
    (smaller : ∀ u, drawingSize u < drawingSize w → CompatibleDrawingOrders u) (first : Bool) :
    (∃ layout : TunnelWallOrder first w.get, RespectsTunnelNesting layout x h) ∨ TerminalAnchorObstruction x h g q := by
  classical
  by_cases works : ∃ layout : TunnelWallOrder first w.get, RespectsTunnelNesting layout x h
  · exact Or.inl works
  refine Or.inr ⟨?_, ?_⟩
  · intro t atTip terminal away a aRoof aTip aPort reaches links
    subst q
    by_contra other
    have fit := TerminalCeilingAnchor.of_unique_contact_maximum away (by
      exact (Fin.castSucc_lt_succ (i := t)).ne) aPort aRoof aTip reaches links
      (fun b maximum => by_contra fun ne => other ⟨b, ne, maximum⟩)
    exact works (TerminalCeilingPlacement.exists_layout_below_highest_of_final (Or.inr (Or.inr ⟨a, fit⟩))
      order injective checked terminal away high lower smaller first)
  · intro t atTip initial away a aRoof aTip aPort reaches links
    subst q
    by_contra other
    have fit := TerminalCeilingAnchor.of_unique_contact_maximum away (by
      exact (Fin.castSucc_lt_succ (i := t)).ne.symm) aPort aRoof aTip reaches links
      (fun b maximum => by_contra fun ne => other ⟨b, ne, maximum⟩)
    exact works (InitialTerminalCeilingPlacement.exists_layout (Or.inr (Or.inr ⟨a, fit⟩))
      order injective checked initial away high lower smaller first)

end MapFolding.ComponentAssembly
