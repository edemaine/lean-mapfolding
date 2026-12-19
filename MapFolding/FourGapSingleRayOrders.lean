import MapFolding.FourGapSingleRay

/-! Wall orders for the four-gap component with one internal ray. -/

namespace MapFolding.ComponentAssembly

open GluingCandidate RayDiagram RayDiagram.Segment RayFaceAccounting StackAssembly
  TunnelInsertion TunnelWallOrder

variable {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
variable {first : Bool} (blocks : Blocks first x) {i : Fin (blocks.boundaries + 1)}

private inductive FourthPlacement where
  | enclosesCeiling | separate | insideNear | enclosesNear
  deriving DecidableEq

private def oneSide (p a b : Nat × Nat) : Prop :=
  (BelowTunnel p a ∧ BelowTunnel p b) ∨ (BelowTunnel a p ∧ BelowTunnel b p)

private def singleRayRank (placement : FourthPlacement) (nearBelow : Bool) (p : Wall 3) : Nat :=
  let intervals : List (Nat × Nat) := match placement with
    | .enclosesCeiling => if nearBelow then [(2, 3), (4, 5), (1, 6), (0, 7)]
        else [(4, 5), (2, 3), (1, 6), (0, 7)]
    | .separate => if nearBelow then [(3, 4), (5, 6), (0, 7), (1, 2)]
        else [(5, 6), (3, 4), (0, 7), (1, 2)]
    | .insideNear => if nearBelow then [(1, 4), (5, 6), (0, 7), (2, 3)]
        else [(3, 6), (1, 2), (0, 7), (4, 5)]
    | .enclosesNear => if nearBelow then [(2, 3), (5, 6), (0, 7), (1, 4)]
        else [(4, 5), (1, 2), (0, 7), (3, 6)]
  wallOf (intervals[p.2.val]?.getD (0, 0)) p.1

private instance (a b : Nat × Nat) : Decidable (BelowTunnel a b) := by
  unfold BelowTunnel
  infer_instance

private instance (a b : Nat × Nat) : Decidable (InsideTunnel a b) := by
  unfold InsideTunnel
  infer_instance

private instance (a b : Nat × Nat) : Decidable (LaminarTunnels a b) := by
  unfold LaminarTunnels
  infer_instance

private instance (p a b : Nat × Nat) : Decidable (oneSide p a b) := by
  unfold oneSide
  infer_instance

private theorem singleRayRank_valid (placement : FourthPlacement) (nearBelow : Bool) :
    let rank := singleRayRank placement nearBelow
    let t := coordinateInterval rank
    Function.Injective rank ∧
    (∀ p, rank (false, p) < rank (true, p)) ∧
    (∀ p q, p ≠ q → LaminarTunnels (t p) (t q)) ∧
    InsideTunnel (t 0) (t 2) ∧ InsideTunnel (t 1) (t 2) ∧
    (if nearBelow then BelowTunnel (t 0) (t 1) else BelowTunnel (t 1) (t 0)) ∧
    (placement = .enclosesCeiling → InsideTunnel (t 2) (t 3)) ∧
    (placement ≠ .enclosesCeiling → InsideTunnel (t 3) (t 2)) ∧
    (placement = .separate → oneSide (t 3) (t 0) (t 1)) ∧
    (placement = .insideNear → InsideTunnel (t 3) (t 0)) ∧
    (placement = .enclosesNear → InsideTunnel (t 0) (t 3)) ∧
    (placement = .insideNear ∨ placement = .enclosesNear → oneSide (t 1) (t 0) (t 3)) := by
  unfold Function.Injective
  cases placement <;> cases nearBelow <;> decide

private theorem wall_range {coord : Wall word.length → Nat}
    (ordered : ∀ p, coord (false, p) < coord (true, p)) (p : Gap word) (s : Bool) :
    coord (false, p) ≤ coord (s, p) ∧ coord (s, p) ≤ coord (true, p) := by
  cases s
  · exact ⟨le_rfl, (ordered p).le⟩
  · exact ⟨(ordered p).le, le_rfl⟩

private theorem wall_includes {coord : Wall word.length → Nat}
    (ordered : ∀ p, coord (false, p) < coord (true, p))
    {p q : Gap word} (inner : InsideTunnel (coordinateInterval coord p) (coordinateInterval coord q))
    (s : Bool) : coord (false, q) ≤ coord (s, p) ∧ coord (s, p) ≤ coord (true, q) :=
  ⟨inner.1.le.trans (wall_range ordered p s).1, (wall_range ordered p s).2.trans inner.2.le⟩

private theorem walls_one_side {coord : Wall word.length → Nat}
    (ordered : ∀ p, coord (false, p) < coord (true, p)) {p a b : Gap word}
    (apart : oneSide (coordinateInterval coord p) (coordinateInterval coord a) (coordinateInterval coord b))
    (s u v : Bool) :
    (coord (s, p) ≤ coord (u, a) ∧ coord (s, p) ≤ coord (v, b)) ∨
    (coord (u, a) ≤ coord (s, p) ∧ coord (v, b) ≤ coord (s, p)) := by
  have wallLe {p q : Gap word} (below : BelowTunnel (coordinateInterval coord p) (coordinateInterval coord q))
      (u v : Bool) : coord (u, p) ≤ coord (v, q) :=
    (wall_range ordered p u).2.trans (below.le.trans (wall_range ordered q v).1)
  exact apart.imp (fun ⟨pa, pb⟩ => ⟨wallLe pa s u, wallLe pb s v⟩)
    (fun ⟨ap, bp⟩ => ⟨wallLe ap u s, wallLe bp v s⟩)

private theorem avoids_of_one_side {a b p : Nat}
    (side : (p ≤ a ∧ p ≤ b) ∨ (a ≤ p ∧ b ≤ p)) : ¬ BetweenWalls a b p := by
  unfold BetweenWalls
  omega

private theorem alternation_of_between {a b p q : Nat}
    (hp : ¬ BetweenWalls a b p) (hq : ¬ BetweenWalls a b q) : ¬ Alternates a b p q := by
  unfold BetweenWalls at hp hq
  unfold Alternates
  omega

private theorem ray_step_from_order {j : Fin word.length} (ray : (word.get j).switchWalls = true)
    {a b : Nat × Nat} (compare : if (word.get j == .north) ^^ tunnelPhase first word.get j.castSucc
      then BelowTunnel a b else BelowTunnel b a) :
    TunnelStep (word.get j) (tunnelPhase first word.get j.castSucc) a b := by
  cases letter : word.get j <;> simp only [letter, Junction.switchWalls, Bool.false_eq_true] at ray
  all_goals cases phase : tunnelPhase first word.get j.castSucc <;>
    rw [letter, phase] at compare <;> simpa [TunnelStep, phase] using compare


private def CutPair (t : Fin word.length) (a b : Gap word) : Prop :=
  (t.castSucc = a ∧ t.succ = b) ∨ (t.castSucc = b ∧ t.succ = a)

private theorem CutPair.symm {t : Fin word.length} {a b : Gap word} :
    CutPair t a b → CutPair t b a := Or.symm

private theorem CutPair.left {t : Fin word.length} {a b : Gap word} (pair : CutPair t a b) :
    GapIncident a t := pair.elim (fun h => Or.inl h.1.symm) (fun h => Or.inr h.2.symm)

private theorem CutPair.right {t : Fin word.length} {a b : Gap word} (pair : CutPair t a b) :
    GapIncident b t := pair.symm.left

private theorem different_sides {j k : Fin word.length} {p : Gap word}
    (ne : j ≠ k) (atJ : GapIncident p j) (atK : GapIncident p k) : j.val % 2 ≠ k.val % 2 := by
  intro side
  obtain ⟨ll, lr, rl, rr⟩ := separated_cuts ne side
  rcases atJ with u | u <;> rcases atK with v | v
  exacts [ll (u.symm.trans v), lr (u.symm.trans v), rl (u.symm.trans v), rr (u.symm.trans v)]

private structure SingleRayRoles (blocks : Blocks first x) (i : Fin (blocks.boundaries + 1))
    (height : RunIndex word → Nat) (r : Fin word.length) (g d n f : Gap word) where
  rayPorts : CutPair r n f
  columns : blocks.columns i = {n, f, g, d}
  nearInterior : InGap x (gapLeft word n) g ∧ InGap x (gapRight word n) g
  rayDisjoint : ¬ GapOverlap x n f
  farDisjoint : ¬ GapOverlap x d f
  fourthOverlap : GapOverlap x d g
  insideIfLowAndOverlap : height (gapRun word d) < height (gapRun word g) →
    GapOverlap x d n → InGap x (gapLeft word d) g ∧ InGap x (gapRight word d) g

private theorem roles_of_single_ray
    {g d : Gap word} {r : Fin word.length} (chain : FourGapSingleRay blocks (i := i) height g d r)
    (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (checked : check (drawWord x height) = true)
    (top : ∀ a b : Gap word, blocks.index a = blocks.index b ↔
      Segment.topComponent checked (gapSegment order injective a) =
        Segment.topComponent checked (gapSegment order injective b)) :
    ∃ n f, Nonempty (SingleRayRoles blocks i height r g d n f) := by
  let a := leftTunnelColumn word r
  let b := rightTunnelColumn word r
  have rayPorts : CutPair r a b := by
    cases dir : goingRight word r.val <;> simp [CutPair, a, b, leftTunnelColumn, rightTunnelColumn, dir]
  obtain ⟨endA, startB⟩ := adjacent_ray_gaps r chain.visible.1
  have aEnd : x (gapRight word a) = x (markerPoint r) := congrArg x endA
  have bStart : x (gapLeft word b) = x (markerPoint r) := congrArg x startB
  have aw := order.gaps a
  have bw := order.gaps b
  have dw := order.gaps d
  have gin := chain.visible.2.1
  unfold InGap at gin
  have apart : ¬ GapOverlap x a b := by unfold GapOverlap; omega
  obtain ⟨dg, _, inside⟩ := chain.fourth_overlap_geometry blocks order injective checked top
  have swap : blocks.columns i = {b, a, g, d} := by
    rw [chain.columns]
    ext p
    simp only [Finset.mem_insert, Finset.mem_singleton]
    exact or_left_comm
  have span := chain.full_ceiling_bounds blocks order injective checked top
  change (x (gapRight word d) < x (markerPoint r) ∧
      x (gapLeft word g) < x (gapLeft word a) ∧ x (gapRight word g) = x (gapRight word b) ∧
      x (gapLeft word g) ≤ x (gapLeft word d)) ∨
    (x (markerPoint r) < x (gapLeft word d) ∧
      x (gapRight word b) < x (gapRight word g) ∧ x (gapLeft word a) = x (gapLeft word g) ∧
      x (gapRight word d) ≤ x (gapRight word g)) at span
  rcases span with ⟨left, aLeft, _, _⟩ | ⟨right, bRight, _, _⟩
  · refine ⟨a, b, ⟨rayPorts, chain.columns, ?_, apart, ?_, dg, ?_⟩⟩
    · unfold InGap
      omega
    · unfold GapOverlap
      omega
    · intro low hit
      have h := inside low (Or.inl hit)
      unfold InGap
      omega
  · refine ⟨b, a, ⟨rayPorts.symm, swap, ?_, fun h => apart h.symm, ?_, dg, ?_⟩⟩
    · unfold InGap
      omega
    · unfold GapOverlap
      omega
    · intro low hit
      have h := inside low (Or.inr hit)
      unfold InGap
      omega

private theorem no_through_of_incident {p : Gap word} {t : Fin word.length}
    (atP : GapIncident p t) : ¬ InGap x (markerPoint t) p := by
  have pos := marker_at_end_of_incident_gap (x := x) atP
  unfold InGap
  omega

private theorem through_near_of_incident
    {g d n f : Gap word} {r t : Fin word.length} (roles : SingleRayRoles blocks i height r g d n f)
    (atNear : GapIncident n t) : InGap x (markerPoint t) g := by
  rcases marker_at_end_of_incident_gap (x := x) atNear with lo | hi
  · rw [InGap, lo]
    exact roles.nearInterior.1
  · rw [InGap, hi]
    exact roles.nearInterior.2

private theorem turn_of_retained_not_ray
    {g d : Gap word} {r t : Fin word.length} (chain : FourGapSingleRay blocks (i := i) height g d r)
    (kept : RetainedCut (blocks.columns i) t) (ne : t ≠ r) : (word.get t).switchWalls = false :=
  Bool.eq_false_iff.mpr fun ray => ne (chain.onlyRay t kept ray)

private theorem retained_turn_shapes
    {g d n f : Gap word} {r t : Fin word.length} (roles : SingleRayRoles blocks i height r g d n f)
    (order : WordDrawingOrder x height) (kept : RetainedCut (blocks.columns i) t)
    (turn : (word.get t).switchWalls = false) :
    CutPair t f g ∨ CutPair t d g ∨ CutPair t n d := by
  have overlap := RayStationStack.incident_gaps_overlap_of_turn order turn
  have distinct : t.castSucc ≠ t.succ := by
    intro eq
    have pos : t.val = t.val + 1 := congrArg Fin.val eq
    omega
  have cases_mem {p : Gap word} (mem : p ∈ blocks.columns i) : p = n ∨ p = f ∨ p = g ∨ p = d := by
    simpa only [roles.columns, Finset.mem_insert, Finset.mem_singleton] using mem
  rcases cases_mem kept.1 with left | left | left | left <;>
    rcases cases_mem kept.2 with right | right | right | right
  all_goals
    first
    | exact Or.inl (Or.inl ⟨left, right⟩)
    | exact Or.inl (Or.inr ⟨left, right⟩)
    | exact Or.inr (Or.inl (Or.inl ⟨left, right⟩))
    | exact Or.inr (Or.inl (Or.inr ⟨left, right⟩))
    | exact Or.inr (Or.inr (Or.inl ⟨left, right⟩))
    | exact Or.inr (Or.inr (Or.inr ⟨left, right⟩))
    | exact (distinct (left.trans right.symm)).elim
    | rw [left, right] at overlap
      first | exact (roles.rayDisjoint overlap).elim | exact (roles.rayDisjoint overlap.symm).elim |
        exact (roles.farDisjoint overlap).elim | exact (roles.farDisjoint overlap.symm).elim |
        exact (no_through_of_incident (Or.inl left.symm) (through_near_of_incident blocks roles (Or.inr right.symm))).elim |
        exact (no_through_of_incident (Or.inr right.symm) (through_near_of_incident blocks roles (Or.inl left.symm))).elim


private def wallsOutside (coord : Wall word.length → Nat) (p a b : Gap word) : Prop :=
  ∀ s u v : Bool,
    (coord (s, p) ≤ coord (u, a) ∧ coord (s, p) ≤ coord (v, b)) ∨
    (coord (u, a) ≤ coord (s, p) ∧ coord (v, b) ≤ coord (s, p))

private theorem wallsOutside_of_contains {coord : Wall word.length → Nat}
    (ordered : ∀ q, coord (false, q) < coord (true, q)) {p a b : Gap word}
    (ah : InsideTunnel (coordinateInterval coord a) (coordinateInterval coord p))
    (bh : InsideTunnel (coordinateInterval coord b) (coordinateInterval coord p)) :
    wallsOutside coord p a b := by
  intro s u v
  cases s
  · exact Or.inl ⟨(wall_includes ordered ah u).1, (wall_includes ordered bh v).1⟩
  · exact Or.inr ⟨(wall_includes ordered ah u).2, (wall_includes ordered bh v).2⟩

private theorem exposed_of_outside_pair {coord : Wall word.length → Nat}
    {p a b : Gap word} {t : Fin word.length} (pair : CutPair t a b)
    (outside : wallsOutside coord p a b) (s u : Bool) :
    ¬ BetweenWalls (coord (link word.get t u).1) (coord (link word.get t u).2) (coord (s, p)) := by
  simp only [link]
  rcases pair with ⟨left, right⟩ | ⟨left, right⟩
  · rw [left, right]
    exact avoids_of_one_side (outside s u (u ^^ (word.get t).switchWalls))
  · rw [left, right]
    have both := outside s (u ^^ (word.get t).switchWalls) u
    exact avoids_of_one_side (both.imp And.symm And.symm)

private theorem noncrossing_of_outside_pair {coord : Wall word.length → Nat}
    {p q a b : Gap word} {u v : Fin word.length}
    (uPair : CutPair u a b) (vPair : CutPair v p q)
    (pOut : wallsOutside coord p a b) (qOut : wallsOutside coord q a b) (c e : Bool) :
    ¬ linkCrosses coord (link word.get u c) (link word.get v e) := by
  have pFree (f : Bool) := exposed_of_outside_pair uPair pOut f c
  have qFree (f : Bool) := exposed_of_outside_pair uPair qOut f c
  unfold linkCrosses
  change ¬ Alternates (coord (link word.get u c).1) (coord (link word.get u c).2)
    (coord (e, v.castSucc)) (coord (e ^^ (word.get v).switchWalls, v.succ))
  rcases vPair with ⟨left, right⟩ | ⟨left, right⟩ <;> rw [left, right]
  · exact alternation_of_between (pFree _) (qFree _)
  · exact alternation_of_between (qFree _) (pFree _)

private theorem different_heights_of_overlap (order : WordDrawingOrder x height)
    (injective : Function.Injective height) {a b : Gap word} (ne : a ≠ b)
    (overlap : GapOverlap x a b) : height (gapRun word a) ≠ height (gapRun word b) :=
  fun eq => DiagramCut.gap_run_ne_of_overlap order.gaps ne overlap (injective eq)

private theorem below_ceiling_of_near_turn
    {g d n f : Gap word} {r t : Fin word.length} (roles : SingleRayRoles blocks i height r g d n f)
    (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (stations : ∀ {p q}, IsStation word p → x p = x q → p = q)
    (checked : check (drawWord x height) = true) (turn : (word.get t).switchWalls = false)
    (pair : CutPair t n d) (low : height (gapRun word n) < height (gapRun word g)) :
    height (gapRun word d) < height (gapRun word g) := by
  have clear := (simpleCenterline_drawWord_iff_of_order order injective stations).mp
    (geometryValid_of_check checked).1
  have outside := height_outside_turn_of_through order injective stations clear turn
    (through_near_of_incident blocks roles pair.left)
  rcases pair with ⟨left, right⟩ | ⟨left, right⟩ <;> rw [left, right] at outside <;>
    rcases outside with h | h <;> omega

private theorem no_ceiling_cut_of_inside_fourth
    {g d : Gap word} {t : Fin word.length} (pair : CutPair t d g)
    (inside : InGap x (gapLeft word d) g ∧ InGap x (gapRight word d) g) : False := by
  have pass : InGap x (markerPoint t) g := by
    rcases marker_at_end_of_incident_gap (x := x) pair.left with lo | hi
    · rw [InGap, lo]; exact inside.1
    · rw [InGap, hi]; exact inside.2
  exact no_through_of_incident pair.right pass


/-- Nest the near and fourth tunnels together only if they overlap
under the ceiling. Otherwise the fourth tunnel can enclose the ceiling
or be placed to one side of the two ray tunnels. -/
theorem FourGapSingleRay.exists_local_wall_order
    {g d : Gap word} {r : Fin word.length} (chain : FourGapSingleRay blocks (i := i) height g d r)
    (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (stations : ∀ {p q}, IsStation word p → x p = x q → p = q)
    (checked : check (drawWord x height) = true)
    (top : ∀ a b : Gap word, blocks.index a = blocks.index b ↔
      Segment.topComponent checked (gapSegment order injective a) =
        Segment.topComponent checked (gapSegment order injective b)) :
    Nonempty (blocks.LocalWallOrder height i) := by
  classical
  obtain ⟨n, f, ⟨roles⟩⟩ := roles_of_single_ray blocks chain order injective checked top
  let level (p : Gap word) := height (gapRun word p)
  have rayLevel := congrArg height (ray_same_run r chain.visible.1)
  have fnLevel : level f = level n := by
    rcases roles.rayPorts with ⟨left, right⟩ | ⟨left, right⟩ <;> rw [left, right] at rayLevel
    exacts [rayLevel.symm, rayLevel]
  have ngLow : level n < level g := by
    have low := chain.visible.2.2.1
    rcases roles.rayPorts with ⟨left, right⟩ | ⟨left, right⟩
    · rwa [left] at low
    · rw [left] at low
      exact fnLevel.symm.trans_lt low
  have fgLow : level f < level g := fnLevel.trans_lt ngLow
  have nf : n ≠ f := by
    intro eq
    subst f
    exact roles.rayDisjoint ⟨order.gaps n, order.gaps n⟩
  have ng : n ≠ g := fun eq => ngLow.ne (congrArg level eq)
  have fg : f ≠ g := fun eq => fgLow.ne (congrArg level eq)
  have dNoCut : ¬ GapIncident d r := by
    cases dir : goingRight word r.val
    · exact fun h => h.elim
        (by simpa [rightTunnelColumn, dir] using chain.dNeRight)
        (by simpa [leftTunnelColumn, dir] using chain.dNeLeft)
    · exact fun h => h.elim
        (by simpa [leftTunnelColumn, dir] using chain.dNeLeft)
        (by simpa [rightTunnelColumn, dir] using chain.dNeRight)
  have dn : d ≠ n := fun eq => dNoCut (eq ▸ roles.rayPorts.left)
  have df : d ≠ f := fun eq => dNoCut (eq ▸ roles.rayPorts.right)
  have dg := chain.dNeCeiling
  have dgLevel : level d ≠ level g :=
    different_heights_of_overlap order injective dg roles.fourthOverlap
  let position (p : Gap word) : Fin 4 := if p = n then 0 else if p = f then 1 else if p = g then 2 else 3
  have atN : position n = 0 := by simp [position]
  have atF : position f = 1 := by simp [position, nf.symm]
  have atG : position g = 2 := by simp [position, ng.symm, fg.symm]
  have atD : position d = 3 := by simp [position, dn, df, dg]
  have cases_mem {p : Gap word} (m : p ∈ blocks.columns i) : p = n ∨ p = f ∨ p = g ∨ p = d := by
    simpa only [roles.columns, Finset.mem_insert, Finset.mem_singleton] using m
  have posInj : Set.InjOn position {p | p ∈ blocks.columns i} := by
    intro p pm q qm same
    rcases cases_mem pm with rfl | rfl | rfl | rfl <;> rcases cases_mem qm with rfl | rfl | rfl | rfl <;>
      simp [atN, atF, atG, atD] at same ⊢
  let placement := if level g < level d then FourthPlacement.enclosesCeiling
    else if GapOverlap x d n then
      if level d < level n then FourthPlacement.insideNear else FourthPlacement.enclosesNear
    else FourthPlacement.separate
  let advanceBelow := (word.get r == .north) ^^ tunnelPhase first word.get r.castSucc
  let nearBelow := if r.castSucc = n then advanceBelow else !advanceBelow
  let model := singleRayRank placement nearBelow
  let coord (p : Wall word.length) := model (p.1, position p.2)
  let interval := coordinateInterval coord
  have transfer (p : Gap word) : coordinateInterval coord p = coordinateInterval model (position p) := rfl
  obtain ⟨inj, ord, laminar, ngIn, fgIn, rayOrder, topIn, dIn, separate, dInN, nInD, farOutside⟩ :=
    singleRayRank_valid placement nearBelow
  have ordered (p : Gap word) : coord (false, p) < coord (true, p) := ord _
  have ngIn : InsideTunnel (interval n) (interval g) := by simpa only [interval, transfer, atN, atG] using ngIn
  have fgIn : InsideTunnel (interval f) (interval g) := by simpa only [interval, transfer, atF, atG] using fgIn
  have topMatters (high : level g < level d) : InsideTunnel (interval g) (interval d) := by
    simpa only [interval, transfer, atG, atD] using topIn (by simp [placement, high])
  have lowMatters (low : level d < level g) : InsideTunnel (interval d) (interval g) := by
    change InsideTunnel (coordinateInterval model (position d)) (coordinateInterval model (position g))
    rw [atD, atG]
    apply dIn
    have nh : ¬ level g < level d := low.not_gt
    by_cases overlap : GapOverlap x d n <;> by_cases lower : level d < level n <;> simp [placement, nh, overlap, lower]
  have farOutside (low : level d < level g) (hit : GapOverlap x d n) :
      wallsOutside coord f n d := by
    apply walls_one_side ordered
    have mode : placement = .insideNear ∨ placement = .enclosesNear := by
      by_cases lower : level d < level n <;> simp [placement, low.not_gt, hit, lower]
    simpa only [transfer, atF, atN, atD] using farOutside mode
  have dAside (low : level d < level g) (away : ¬ GapOverlap x d n) : wallsOutside coord d n f := by
    apply walls_one_side ordered
    simpa only [transfer, atD, atN, atF] using separate (by simp [placement, low.not_gt, away])
  have transInside {p q z : Gap word}
      (inner : InsideTunnel (interval p) (interval q)) (outer : InsideTunnel (interval q) (interval z)) :
      InsideTunnel (interval p) (interval z) :=
    ⟨outer.1.trans inner.1, inner.2.trans outer.2⟩
  have contains {p q : Gap word} (pm : p ∈ blocks.columns i) (qm : q ∈ blocks.columns i)
      (hit : GapOverlap x p q) (low : level p < level q) : InsideTunnel (interval p) (interval q) := by
    rcases cases_mem pm with pn | pf | pg | pd <;> rcases cases_mem qm with qn | qf | qg | qd <;>
      subst p <;> subst q
    all_goals
      try first | exact ngIn | exact fgIn | exact topMatters low | exact lowMatters low |
        exact (roles.farDisjoint hit).elim | exact (roles.farDisjoint hit.symm).elim |
        exact ((lt_irrefl _) low).elim | exact (ngLow.not_gt low).elim | exact (fgLow.not_gt low).elim |
        exact (fnLevel.not_lt low).elim | exact (fnLevel.not_gt low).elim
    · by_cases high : level g < level d
      · exact transInside ngIn (topMatters high)
      · simpa only [interval, transfer, atN, atD] using nInD (by simp [placement, high, hit.symm, low.not_gt])
    · have high : ¬ level g < level d := (low.trans ngLow).not_gt
      simpa only [interval, transfer, atD, atN] using dInN (by simp [placement, high, hit, low])
  have rStep : TunnelStep (word.get r) (tunnelPhase first word.get r.castSucc)
      (interval r.castSucc) (interval r.succ) := by
    apply ray_step_from_order chain.visible.1
    change if advanceBelow then BelowTunnel (interval r.castSucc) (interval r.succ)
      else BelowTunnel (interval r.succ) (interval r.castSucc)
    rcases roles.rayPorts with ⟨left, right⟩ | ⟨left, right⟩ <;> rw [left, right]
    · simpa only [interval, transfer, atN, atF, model, nearBelow, left, ↓reduceIte] using rayOrder
    · cases dir : advanceBelow <;>
        simpa [interval, transfer, atN, atF, model, nearBelow, left, nf, nf.symm, dir] using rayOrder
  have step (t : Fin word.length) (kept : RetainedCut (blocks.columns i) t) :
      TunnelStep (word.get t) (tunnelPhase first word.get t.castSucc) (interval t.castSucc) (interval t.succ) := by
    by_cases eq : t = r
    · exact eq.symm ▸ rStep
    have turn := turn_of_retained_not_ray blocks chain kept eq
    have hit := RayStationStack.incident_gaps_overlap_of_turn order turn
    cases letter : word.get t with
    | north => rw [letter] at turn; cases turn
    | south => rw [letter] at turn; cases turn
    | east => exact contains kept.2 kept.1 hit.symm (order.east t letter)
    | west => exact contains kept.1 kept.2 hit (order.west t letter)
  have nearTurn {t : Fin word.length} (turn : (word.get t).switchWalls = false)
      (pair : CutPair t n d) :
      wallsOutside coord f n d ∧ wallsOutside coord g n d := by
    have low := below_ceiling_of_near_turn blocks roles order injective stations checked turn pair ngLow
    have hit := RayStationStack.incident_gaps_overlap_of_turn order turn
    have dnHit : GapOverlap x d n := by
      rcases pair with ⟨left, right⟩ | ⟨left, right⟩ <;> rw [left, right] at hit
      exacts [hit.symm, hit]
    exact ⟨farOutside low dnHit, wallsOutside_of_contains ordered ngIn (lowMatters low)⟩
  have ceilingTurn {t : Fin word.length} (pair : CutPair t d g) : wallsOutside coord d n f := by
    by_cases high : level g < level d
    · exact wallsOutside_of_contains ordered (transInside ngIn (topMatters high)) (transInside fgIn (topMatters high))
    have low : level d < level g := (le_of_not_gt high).lt_of_ne dgLevel
    by_cases hit : GapOverlap x d n
    · exact (no_ceiling_cut_of_inside_fourth pair (roles.insideIfLowAndOverlap low hit)).elim
    · exact dAside low hit
  have gFree := wallsOutside_of_contains ordered ngIn fgIn
  have rayLinks (t : Fin word.length) (kept : RetainedCut (blocks.columns i) t) (ne : r ≠ t)
      (side : r.val % 2 = t.val % 2) (a b : Bool) :
      ¬ linkCrosses coord (link word.get r a) (link word.get t b) := by
    have turn := turn_of_retained_not_ray blocks chain kept ne.symm
    rcases retained_turn_shapes blocks roles order kept turn with fgPair | dgPair | ndPair
    · exact (different_sides ne roles.rayPorts.right fgPair.left side).elim
    · exact noncrossing_of_outside_pair roles.rayPorts dgPair (ceilingTurn dgPair) gFree a b
    · exact (different_sides ne roles.rayPorts.left ndPair.left side).elim
  have turnPair (u v : Fin word.length) (turnU : (word.get u).switchWalls = false)
      (uPair : CutPair u n d) (vPair : CutPair v f g) (a b : Bool) :
      ¬ linkCrosses coord (link word.get u a) (link word.get v b) :=
    noncrossing_of_outside_pair uPair vPair (nearTurn turnU uPair).1 (nearTurn turnU uPair).2 a b
  let localOrder : PartialWallOrder first word.get (blocks.columns i) := {
    coord := coord
    distinct := by
      intro p pm q qm same
      have eq := inj same
      exact Prod.ext (congrArg (fun p : Wall 3 => p.1) eq) (posInj pm qm (congrArg Prod.snd eq))
    ordered := fun p _ => ordered p
    laminar := by
      intro p q pm qm ne
      simpa only [transfer] using laminar (position p) (position q) (fun eq => ne (posInj pm qm eq))
    step := step
    links := by
      intro u v uk vk ne side a b
      by_cases firstRay : u = r
      · subst u
        exact rayLinks v vk ne side a b
      by_cases secondRay : v = r
      · subst v
        exact fun cross => rayLinks u uk ne.symm side.symm b a (Or.symm cross)
      have uTurn := turn_of_retained_not_ray blocks chain uk firstRay
      have vTurn := turn_of_retained_not_ray blocks chain vk secondRay
      rcases retained_turn_shapes blocks roles order uk uTurn with uf | ud | un <;>
        rcases retained_turn_shapes blocks roles order vk vTurn with vf | vd | vn
      · exact (different_sides ne uf.right vf.right side).elim
      · exact (different_sides ne uf.right vd.right side).elim
      · exact fun cross => turnPair v u vTurn vn uf b a (Or.symm cross)
      · exact (different_sides ne ud.right vf.right side).elim
      · exact (different_sides ne ud.right vd.right side).elim
      · exact (different_sides ne ud.left vn.right side).elim
      · exact turnPair u v uTurn un vf a b
      · exact (different_sides ne un.right vd.left side).elim
      · exact (different_sides ne un.left vn.left side).elim
  }
  refine ⟨⟨localOrder, fun pm qm hit low => contains pm qm hit low, ?_⟩⟩
  intro j jCross p port pm s t tKept side u
  have ne : j ≠ t := fun eq =>
    jCross (eq ▸ (blocks.mem_columns.mp tKept.1).symm.trans (blocks.mem_columns.mp tKept.2))
  change ¬ BetweenWalls (coord (link word.get t u).1) (coord (link word.get t u).2) (coord (s, p))
  by_cases ray : t = r
  · subst t
    rcases cases_mem pm with pn | pf | pg | pd <;> subst p
    · exact (different_sides ne port roles.rayPorts.left side.symm).elim
    · exact (different_sides ne port roles.rayPorts.right side.symm).elim
    · exact exposed_of_outside_pair roles.rayPorts gFree s u
    · have dFree : wallsOutside coord d n f := by
        by_cases high : level g < level d
        · exact wallsOutside_of_contains ordered (transInside ngIn (topMatters high)) (transInside fgIn (topMatters high))
        have low : level d < level g := (le_of_not_gt high).lt_of_ne dgLevel
        by_cases overlap : GapOverlap x d n
        · have inside := roles.insideIfLowAndOverlap low overlap
          have pass : InGap x (markerPoint j) g := by
            rcases marker_at_end_of_incident_gap (x := x) port with left | right
            · rw [InGap, left]; exact inside.1
            · rw [InGap, right]; exact inside.2
          exact (((blocks.atBoundary j jCross).2.1.separated g).elim pass.2.not_ge pass.1.not_ge).elim
        · exact dAside low overlap
      exact exposed_of_outside_pair roles.rayPorts dFree s u
  · have turn := turn_of_retained_not_ray blocks chain tKept ray
    rcases retained_turn_shapes blocks roles order tKept turn with fgPair | dgPair | ndPair
    · exact (chain.port_opposite_ceiling_turn blocks order injective stations checked top
        jCross port pm turn fgPair.right side.symm).elim
    · exact (chain.port_opposite_ceiling_turn blocks order injective stations checked top
        jCross port pm turn dgPair.right side.symm).elim
    · obtain ⟨fFree, gFree⟩ := nearTurn turn ndPair
      rcases cases_mem pm with pn | pf | pg | pd <;> subst p
      · exact (different_sides ne port ndPair.left side.symm).elim
      · exact exposed_of_outside_pair ndPair fFree s u
      · exact exposed_of_outside_pair ndPair gFree s u
      · exact (different_sides ne port ndPair.right side.symm).elim

end MapFolding.ComponentAssembly
