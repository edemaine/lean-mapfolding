import MapFolding.FinalCeilingOrders
import MapFolding.DisjointAnchors
import MapFolding.TerminalWindow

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

private theorem ray_columns_disjoint_in_partial_order {cols : Finset (Gap w)}
    (old : PartialWallOrder first w.get cols) {k : Fin w.length}
    (kept : RetainedCut cols k) (ray : (w.get k).switchWalls = true) :
    BelowTunnel (coordinateInterval old.coord k.castSucc) (coordinateInterval old.coord k.succ) ∨
      BelowTunnel (coordinateInterval old.coord k.succ) (coordinateInterval old.coord k.castSucc) := by
  have step := old.step k kept
  cases kind : w.get k <;> cases phase : tunnelPhase first w.get k.castSucc <;>
    simp only [kind, Junction.switchWalls, Bool.false_eq_true] at ray <;>
    simp only [kind, phase, TunnelStep, Bool.false_eq_true, ite_false, ite_true] at step <;>
    first | exact Or.inl step | exact Or.inr step

/-- Fill in ordered coordinates for the two removed ceilings solely
to apply the geometric exposure lemma to retained walls. -/
private theorem exposed_by_gap_geometry
    (order : WordDrawingOrder x h) (injective : Function.Injective h)
    (stations : ∀ {s t}, IsStation w s → x s = x t → s = t)
    (checked : check (drawWord x h) = true)
    (separate : ¬ GapOverlap x g c)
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
  rcases free with through | ⟨l, r⟩ | ⟨l, r⟩
  · let bound := (Finset.univ : Finset (Wall w.length)).sup old.coord + 2
    let coord (wall : Wall w.length) : Nat :=
      if wall.2 ∈ cols then old.coord wall + 1 else if wall.1 then bound else 0
    have before (wall : Wall w.length) : old.coord wall + 1 < bound :=
      Nat.succ_lt_succ (Nat.lt_succ_of_le (Finset.le_sup (f := old.coord) (Finset.mem_univ wall)))
    have ordered (i : Gap w) : coord (false, i) < coord (true, i) := by
      by_cases mem : i ∈ cols
      · simpa only [coord, ite_eq_left mem, Nat.add_lt_add_iff_right] using old.ordered i mem
      · simp [coord, mem, bound]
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
        · simpa only [InsideTunnel, coordinateInterval, coord, ite_eq_left hm, ite_eq_right jm,
            Bool.false_eq_true, ite_false, ite_true] using ⟨Nat.zero_lt_succ _, before (true, i)⟩
      · have outside := cap hm
        by_cases jm : j ∈ cols
        · have ne : j ≠ c ∧ j ≠ g := by simpa only [cols, Finset.mem_erase, Finset.mem_univ, and_true] using jm
          obtain ⟨lg, lc⟩ := lower j ne.2 ne.1
          rcases outside with rfl | rfl
          · exact (lg.not_gt low).elim
          · exact (lc.not_gt low).elim
        · rcases outside with rfl | rfl <;> rcases cap jm with rfl | rfl
          · exact ((lt_irrefl _) low).elim
          · exact (separate overlap).elim
          · exact (separate overlap.symm).elim
          · exact ((lt_irrefl _) low).elim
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

private theorem link_region_in_lower_order
    (order : WordDrawingOrder x h) (injective : Function.Injective h)
    (stations : ∀ {s t}, IsStation w s → x s = x t → s = t)
    (checked : check (drawWord x h) = true)
    (separate : ¬ GapOverlap x g c)
    (lower : ∀ p : Gap w, p ≠ g → p ≠ c → h (gapRun w p) < h (gapRun w g) ∧
      h (gapRun w p) < h (gapRun w c))
    (old : PartialWallOrder first w.get ((Finset.univ.erase g).erase c))
    (nested : ∀ {p q}, p ∈ (Finset.univ.erase g).erase c → q ∈ (Finset.univ.erase g).erase c →
      GapOverlap x p q → h (gapRun w p) < h (gapRun w q) →
      InsideTunnel (coordinateInterval old.coord p) (coordinateInterval old.coord q))
    {q p : Gap w} (qm : q ∈ (Finset.univ.erase g).erase c) (pm : p ∈ (Finset.univ.erase g).erase c)
    (rises : Rising x h p q)
    {k : Fin w.length} (kept : RetainedCut ((Finset.univ.erase g).erase c) k)
    (agreement : GapLinkRegionAgreement x h p q k) (a b : Bool) :
    let e := link w.get k b
    BetweenOuterSlot (old.coord e.1) (old.coord e.2) (old.coord (a, q)) a ↔
      BetweenWalls (old.coord e.1) (old.coord e.2) (old.coord (a, p)) := by
  let cols := (Finset.univ.erase g).erase c
  let e := link w.get k b
  let inside (i j : Gap w) := InsideTunnel (coordinateInterval old.coord i) (coordinateInterval old.coord j)
  have ns {i j : Gap w} (walk : Rising x h i j) (jm : j ∈ cols) :=
    compare_rising_in_lower_order old lower (@nested) walk jm
  have pq : inside p q := ns rises qm
  have pWide := old.ordered p pm
  have qWide := old.ordered q qm
  have leftWide := old.ordered _ kept.1
  have rightWide := old.ordered _ kept.2
  have band (swapped : Bool) (l r : Gap w)
      (ll : k.castSucc = if swapped then r else l) (rr : k.succ = if swapped then l else r)
      (lo : inside l p) (hi : inside q r) (wide : old.coord (false, l) < old.coord (true, l)) :
      BetweenOuterSlot (old.coord e.1) (old.coord e.2) (old.coord (a, q)) a ↔
        BetweenWalls (old.coord e.1) (old.coord e.2) (old.coord (a, p)) := by
    cases ray : (w.get k).switchWalls
    · cases swapped <;> cases a <;> cases b <;>
        simp only [e, link, ray, Bool.xor_false, BetweenOuterSlot, BetweenWalls,
          Bool.false_eq_true, ite_false, ite_true] at ll rr ⊢ <;> rw [ll, rr] <;>
        simp only [inside, InsideTunnel, coordinateInterval] at lo hi pq <;> omega
    · have apart := ray_columns_disjoint_in_partial_order old kept ray
      rw [ll, rr] at apart
      cases swapped <;> rcases apart with sep | sep <;>
        simp only [inside, BelowTunnel, InsideTunnel, coordinateInterval, Bool.false_eq_true,
          ite_false, ite_true] at lo hi pq sep <;> omega
  have atEnd (isLeft : Bool) (i : Gap w)
      (ll : k.castSucc = if isLeft then q else i) (rr : k.succ = if isLeft then i else q)
      (pi : inside p i) (iq : inside i q) (wide : old.coord (false, i) < old.coord (true, i)) :
      BetweenOuterSlot (old.coord e.1) (old.coord e.2) (old.coord (a, q)) a ↔
        BetweenWalls (old.coord e.1) (old.coord e.2) (old.coord (a, p)) := by
    cases ray : (w.get k).switchWalls
    · cases isLeft <;> cases a <;> cases b <;>
        simp only [e, link, ray, Bool.xor_false, BetweenOuterSlot, BetweenWalls,
          Bool.false_eq_true, ite_false, ite_true] at ll rr ⊢ <;> rw [ll, rr] <;>
        simp only [inside, InsideTunnel, coordinateInterval] at pi iq <;> omega
    · have apart := ray_columns_disjoint_in_partial_order old kept ray
      rw [ll, rr] at apart
      cases isLeft <;> rcases apart with sep | sep <;>
        simp only [inside, BelowTunnel, InsideTunnel, coordinateInterval, Bool.false_eq_true,
          ite_false, ite_true] at iq sep <;> omega
  rcases agreement with ⟨⟨neL, neR⟩, relation⟩ | ⟨atL, own, around⟩ | ⟨atR, own, around⟩
  · rcases relation with ⟨pFree, qFree⟩ | ⟨ray, host⟩ | ⟨lo, hi⟩ | ⟨lo, hi⟩
    · have pOutside := exposed_by_gap_geometry order injective (fun {_ _} => stations) checked
        separate lower old (@nested) pm kept pFree a b
      have qOutside := exposed_by_gap_geometry order injective (fun {_ _} => stations) checked
        separate lower old (@nested) qm kept qFree a b
      have left : old.coord e.1 ≠ old.coord (a, q) := fun eq =>
        neL.symm (congrArg Prod.snd (old.distinct kept.1 qm eq))
      have right : old.coord e.2 ≠ old.coord (a, q) := fun eq =>
        neR.symm (congrArg Prod.snd (old.distinct kept.2 qm eq))
      exact (betweenOuterSlot_iff_of_ne a left right).trans (iff_of_false qOutside pOutside)
    · have apart := ray_columns_disjoint_in_partial_order old kept ray
      rcases host with left | right
      · have within := ns left kept.1
        rcases apart with sep | sep <;> cases a <;> cases b <;>
          simp only [link, ray, Bool.true_xor, Bool.false_xor, Bool.not_true, BetweenOuterSlot,
            BetweenWalls, Bool.false_eq_true, ite_false, ite_true] <;>
          simp only [inside, BelowTunnel, InsideTunnel, coordinateInterval] at sep within pq <;> omega
      · have within := ns right kept.2
        rcases apart with sep | sep <;> cases a <;> cases b <;>
          simp only [link, ray, Bool.true_xor, Bool.false_xor, Bool.not_true, BetweenOuterSlot,
            BetweenWalls, Bool.false_eq_true, ite_false, ite_true] <;>
          simp only [inside, BelowTunnel, InsideTunnel, coordinateInterval] at sep within pq <;> omega
    · exact band false _ _ rfl rfl (ns lo pm) (ns hi kept.2) leftWide
    · exact band true _ _ rfl rfl (ns lo pm) (ns hi kept.1) rightWide
  · exact atEnd true _ atL.symm rfl (ns around kept.2) (ns own qm) rightWide
  · exact atEnd false _ rfl atR.symm (ns around kept.1) (ns own qm) leftWide

/-- The drawing puts the required gaps and attaching ports inside an
anchor, and gives the port and anchor the same link intervals. -/
def CeilingAnchorInDrawing {w : List Junction} (x : WordPoint w → Nat) (h : RunIndex w → Nat)
    (cols : Finset (Gap w)) (roof anchor : Gap w) : Prop :=
  (∀ i ∈ highestGapContacts x roof, i = anchor ∨ Rising x h i anchor) ∧
  ∀ j, IncidentCut cols roof j →
    portColumn roof j = anchor ∨
      Rising x h (portColumn roof j) anchor ∧
      ∀ k, RetainedCut cols k → j.val % 2 = k.val % 2 →
        GapLinkRegionAgreement x h (portColumn roof j) anchor k

/-- Two anchors inferred from the drawing either belong to disjoint
tunnels at a retained ray, or serve turns on different pages. -/
def DisjointCeilingAnchorsInDrawing {w : List Junction} (x : WordPoint w → Nat) (h : RunIndex w → Nat)
    (g c : Gap w) : Prop :=
  let cols := (Finset.univ.erase g).erase c
  ∃ q ∈ cols, ∃ r ∈ cols,
    CeilingAnchorInDrawing x h cols g q ∧ CeilingAnchorInDrawing x h cols c r ∧
    ((∃ k : Fin w.length, RetainedCut cols k ∧ (w.get k).switchWalls = true ∧
      ((q = k.castSucc ∨ Rising x h q k.castSucc) ∧ (r = k.succ ∨ Rising x h r k.succ) ∨
        (r = k.castSucc ∨ Rising x h r k.castSucc) ∧ (q = k.succ ∨ Rising x h q k.succ))) ∨
      ∀ j k, IncidentCut cols g j → IncidentCut cols c k → j.val % 2 ≠ k.val % 2)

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
  have nest {a b : Gap w} (path : Rising x h a b) (bm : b ∈ cols) :=
    compare_rising_in_lower_order old lower (@nested) path bm
  have older {a b : Gap w} (inside : a = b ∨ Rising x h a b) (bm : b ∈ cols) : a ∈ cols := by
    rcases inside with rfl | path
    · exact bm
    · have ne : b ≠ c ∧ b ≠ g := by simpa only [cols, Finset.mem_erase, Finset.mem_univ, and_true] using bm
      obtain ⟨lowG, lowC⟩ := lower b ne.2 ne.1
      simp only [cols, Finset.mem_erase, Finset.mem_univ, and_true]
      exact ⟨fun eq => lowC.not_gt (eq ▸ path.height_lt), fun eq => lowG.not_gt (eq ▸ path.height_lt)⟩
  obtain ⟨q, qm, r, rm, left, right, distinct⟩ := anchors
  have placement {roof anchor : Gap w} (absent : roof ∉ cols) (am : anchor ∈ cols)
      (fits : CeilingAnchorInDrawing x h cols roof anchor) :
      AnchorPlacement old roof anchor (highestGapContacts x roof) := by
    refine ⟨am, fun _ im => older (fits.1 _ im) am, fun p im => (fits.1 p im).imp id (fun path => nest path am),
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
    · exact link_region_in_lower_order order injective (fun {_ _} => stations) checked separate lower
        old (@nested) am (port_mem inc) path kept (links k kept side) a b
  refine ⟨old, q, r, fun _ pm _ sm low overlap => nested pm sm overlap low,
    placement (by simp [cols]) qm left, placement (by simp [cols]) rm right, ?_⟩
  rcases distinct with ⟨k, kept, ray, sides⟩ | differentPages
  · have transfer {a b u v : Gap w} (um : u ∈ cols) (vm : v ∈ cols)
        (below : BelowTunnel (coordinateInterval old.coord u) (coordinateInterval old.coord v))
        (aFits : a = u ∨ Rising x h a u) (bFits : b = v ∨ Rising x h b v) :
        BelowTunnel (coordinateInterval old.coord a) (coordinateInterval old.coord b) := by
      have rightBound : old.coord (true, a) ≤ old.coord (true, u) :=
        aFits.elim (fun eq => eq ▸ le_rfl) (fun rise => (nest rise um).2.le)
      have leftBound : old.coord (false, v) ≤ old.coord (false, b) :=
        bFits.elim (fun eq => eq ▸ le_rfl) (fun rise => (nest rise vm).1.le)
      exact rightBound.trans_lt (below.trans_le leftBound)
    rcases sides with ⟨qLeft, rRight⟩ | ⟨rLeft, qRight⟩ <;>
      rcases ray_columns_disjoint_in_partial_order old kept ray with lr | rl
    · exact Or.inl (transfer kept.1 kept.2 lr qLeft rRight)
    · exact Or.inr (Or.inl (transfer kept.2 kept.1 rl rRight qLeft))
    · exact Or.inr (Or.inl (transfer kept.1 kept.2 lr rLeft qRight))
    · exact Or.inl (transfer kept.2 kept.1 rl qRight rLeft)
  · exact Or.inr (Or.inr differentPages)

end MapFolding.ComponentAssembly
