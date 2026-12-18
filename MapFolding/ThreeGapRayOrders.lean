import MapFolding.ThreeGapInterfaces
import MapFolding.ComponentLocalOrders

/-! Local wall orders for a three-gap component with an internal ray. -/

namespace MapFolding.ComponentAssembly

open GluingCandidate RayDiagram StackAssembly TunnelInsertion

variable {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
variable {first : Bool} (blocks : Blocks first x)

/-- A gap immediately before or after a junction. -/
def GapIncident (g : Gap word) (j : Fin word.length) : Prop :=
  g = j.castSucc ∨ g = j.succ

/-- A junction abscissa is an endpoint of either incident gap. -/
theorem marker_at_end_of_incident_gap {g : Gap word} {j : Fin word.length} (incident : GapIncident g j) :
    x (markerPoint j) = x (gapLeft word g) ∨ x (markerPoint j) = x (gapRight word g) := by
  rcases incident with rfl | rfl
  · cases dir : goingRight word j.castSucc.val <;>
      simp only [gapLeft, gapRight, dir, Bool.false_eq_true, ↓reduceIte] <;> first | exact Or.inl rfl | exact Or.inr rfl
  · cases dir : goingRight word j.succ.val <;>
      simp only [gapLeft, gapRight, dir, Bool.false_eq_true, ↓reduceIte] <;> first | exact Or.inl rfl | exact Or.inr rfl

private theorem ends_distinct (j : Fin word.length) : j.castSucc ≠ j.succ := by
  intro eq
  have val := congrArg Fin.val eq
  change j.val = j.val + 1 at val
  omega

/-- If an upper gap passes through a ray in a three-gap component and
joins one of its lower gaps at a turn, the other lower gap cannot join
across a separator at its far end. The two lower gaps would constrain
the upper gap, although it sees the internal ray. -/
theorem no_separator_opposite_incident_turn
    (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (checked : check (drawWord x height) = true)
    {c : Fin word.length} (ray : (word.get c).switchWalls = true)
    {g : Gap word} (pass : InGap x (markerPoint c) g)
    (small : AtMostThree blocks.index (blocks.index g))
    {t j : Fin word.length} (touch : GapIncident g t)
    (other : (GapIncident (leftTunnelColumn word c) t ∧ GapIncident (rightTunnelColumn word c) j) ∨
      (GapIncident (rightTunnelColumn word c) t ∧ GapIncident (leftTunnelColumn word c) j)) :
    ¬ DiagramSeparator x (x (markerPoint j)) := by
  intro sep
  let l := leftTunnelColumn word c
  let r := rightTunnelColumn word c
  let seg := RayFaceAccounting.gapSegment order injective
  obtain ⟨endL, startR⟩ := adjacent_ray_gaps c ray
  have lEnd : x (gapRight word l) = x (markerPoint c) := congrArg x endL
  have rStart : x (gapLeft word r) = x (markerPoint c) := congrArg x startR
  obtain ⟨lRun, rRun⟩ := adjacent_ray_runs c ray
  have sameRun : (seg r).run = (seg l).run := by
    apply drawWord_run_eq_of_height injective (seg r).runMem (seg l).runMem
    rw [RayFaceAccounting.gapSegment_height order injective,
      RayFaceAccounting.gapSegment_height order injective, rRun, lRun]
  have floorL : (seg l).run.left ≤ x (gapLeft word l) := ((seg l).bounds checked).1
  have floorR : x (gapRight word r) ≤ (seg l).run.right :=
    sameRun ▸ ((seg r).bounds checked).2
  have tEnd := marker_at_end_of_incident_gap (x := x) touch
  have notT : x (markerPoint t) ≠ x (markerPoint c) := by
    intro eq
    unfold InGap at pass
    omega
  have outside := sep.separated g
  have notJ : x (markerPoint j) ≠ x (markerPoint c) := by
    intro eq
    rw [eq] at outside
    unfold InGap at pass
    omega
  have cover : (seg l).run.left ≤ x (gapLeft word g) ∧ x (gapRight word g) ≤ (seg l).run.right := by
    have lWidth := order.gaps l
    have rWidth := order.gaps r
    unfold InGap at pass
    rcases other with ⟨tl, jr⟩ | ⟨tr, jl⟩
    · have tlEnd := marker_at_end_of_incident_gap (x := x) tl
      have jrEnd := marker_at_end_of_incident_gap (x := x) jr
      change x (markerPoint t) = x (gapLeft word l) ∨ x (markerPoint t) = x (gapRight word l) at tlEnd
      change x (markerPoint j) = x (gapLeft word r) ∨ x (markerPoint j) = x (gapRight word r) at jrEnd
      omega
    · have trEnd := marker_at_end_of_incident_gap (x := x) tr
      have jlEnd := marker_at_end_of_incident_gap (x := x) jl
      change x (markerPoint t) = x (gapLeft word r) ∨ x (markerPoint t) = x (gapRight word r) at trEnd
      change x (markerPoint j) = x (gapLeft word l) ∨ x (markerPoint j) = x (gapRight word l) at jlEnd
      omega
  have matched := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp checked).1).2
  have below := RayStationStack.through_higher order injective matched ray pass
  have floorLow : (seg l).run.height < (seg g).run.height := by
    rw [RayFaceAccounting.gapSegment_height order injective, RayFaceAccounting.gapSegment_height order injective, lRun]
    exact below
  have constrainedG : constrained (drawWord x height) (seg g).run
      (x (gapLeft word g)) (x (gapRight word g)) = true :=
    (constrained_iff _ _ _ _).mpr fun _ lo hi =>
      ⟨(seg l).run, (seg l).runMem, floorLow, cover.1.trans lo, hi.trans_le cover.2⟩
  have free := through_gap_unconstrained_in_three_gap_component blocks order injective checked ray pass small
  exact Bool.false_ne_true (free.symm.trans constrainedG)


private theorem level_ne_of_turn (order : WordDrawingOrder x height)
    {k : Fin word.length} (turn : (word.get k).switchWalls = false) :
    height (gapRun word k.castSucc) ≠ height (gapRun word k.succ) := by
  cases kind : word.get k with
  | north => rw [kind] at turn; cases turn
  | south => rw [kind] at turn; cases turn
  | east => exact (order.east k kind).ne'
  | west => exact (order.west k kind).ne

private theorem different_side_from_internal_turn_of_ray_component
    (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (checked : check (drawWord x height) = true)
    (top : ∀ a b : Gap word, blocks.index a = blocks.index b ↔
      Segment.topComponent checked (RayFaceAccounting.gapSegment order injective a) =
        Segment.topComponent checked (RayFaceAccounting.gapSegment order injective b))
    {c : Fin word.length} (ray : (word.get c).switchWalls = true)
    (internalRay : blocks.index c.castSucc = blocks.index c.succ)
    (small : AtMostThree blocks.index (blocks.index c.castSucc))
    {j k : Fin word.length} (jCross : blocks.index j.castSucc ≠ blocks.index j.succ)
    (turn : (word.get k).switchWalls = false)
    (internalLeft : blocks.index c.castSucc = blocks.index k.castSucc)
    (internalRight : blocks.index c.castSucc = blocks.index k.succ)
    {p : Gap word} (port : GapIncident p j) (inComponent : blocks.index c.castSucc = blocks.index p) :
    j.val % 2 ≠ k.val % 2 := by
  intro side
  have ne : j ≠ k := fun eq => jCross (eq ▸ internalLeft.symm.trans internalRight)
  obtain ⟨ll, lr, rl, rr⟩ := TunnelWallOrder.separated_cuts ne side
  have away : ¬ GapIncident p k := by
    intro occurs
    rcases port with rfl | rfl <;> rcases occurs with eq | eq
    · exact ll eq
    · exact lr eq
    · exact rl eq
    · exact rr eq
  have sameLevel := congrArg height (ray_same_run c ray)
  obtain ⟨g, gAtK, gIn, leftNe, rightNe⟩ :
      ∃ g, GapIncident g k ∧ blocks.index c.castSucc = blocks.index g ∧ g ≠ c.castSucc ∧ g ≠ c.succ := by
    by_cases left : GapIncident k.castSucc c
    · by_cases right : GapIncident k.succ c
      · exfalso
        apply level_ne_of_turn order turn
        rcases left with eqL | eqL <;> rcases right with eqR | eqR <;> rw [eqL, eqR] <;>
          first | exact sameLevel | exact sameLevel.symm
      · exact ⟨k.succ, Or.inr rfl, internalRight, fun eq => right (Or.inl eq), fun eq => right (Or.inr eq)⟩
    · exact ⟨k.castSucc, Or.inl rfl, internalLeft, fun eq => left (Or.inl eq), fun eq => left (Or.inr eq)⟩
  obtain ⟨b, bAtK, bIn, bNe⟩ : ∃ b, GapIncident b k ∧ blocks.index c.castSucc = blocks.index b ∧ b ≠ g := by
    rcases gAtK with rfl | rfl
    · exact ⟨k.succ, Or.inr rfl, internalRight, (ends_distinct k).symm⟩
    · exact ⟨k.castSucc, Or.inl rfl, internalLeft, ends_distinct k⟩
  have all {a : Gap word} (same : blocks.index c.castSucc = blocks.index a) :
      a = c.castSucc ∨ a = c.succ ∨ a = g :=
    small rfl (ends_distinct c) leftNe.symm rightNe.symm internalRay gIn same
  have pNeG : p ≠ g := fun eq => away (eq.symm ▸ gAtK)
  have pNeB : p ≠ b := fun eq => away (eq.symm ▸ bAtK)
  have choices : (GapIncident c.castSucc k ∧ GapIncident c.succ j) ∨ (GapIncident c.succ k ∧ GapIncident c.castSucc j) := by
    rcases (all bIn).imp_right (fun h => h.resolve_right bNe) with rfl | rfl
    · have eq : p = c.succ := ((all inComponent).imp_right (fun h => h.resolve_right pNeG)).resolve_left pNeB
      exact Or.inl ⟨bAtK, eq ▸ port⟩
    · have eq : p = c.castSucc := ((all inComponent).imp_right (fun h => h.resolve_right pNeG)).resolve_right pNeB
      exact Or.inr ⟨bAtK, eq ▸ port⟩
  have facing : (GapIncident (leftTunnelColumn word c) k ∧ GapIncident (rightTunnelColumn word c) j) ∨
      (GapIncident (rightTunnelColumn word c) k ∧ GapIncident (leftTunnelColumn word c) j) := by
    cases dir : goingRight word c.val <;> simpa [leftTunnelColumn, rightTunnelColumn, dir, or_comm] using choices
  have through := third_gap_through_internal_ray blocks order injective checked top ray internalRay small gIn leftNe rightNe
  have smallG : AtMostThree blocks.index (blocks.index g) := gIn ▸ small
  exact no_separator_opposite_incident_turn blocks order injective checked ray through smallG gAtK facing
    (blocks.atBoundary j jCross).2.1

/-- In a three-gap component containing an internal ray, every joining
port is exposed to every internal crease on its folded side. The order
used for this check needs only to respect the overlap nesting. -/
theorem joining_port_exposed_in_three_gap_ray_component
    (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (checked : check (drawWord x height) = true)
    (top : ∀ a b : Gap word, blocks.index a = blocks.index b ↔
      Segment.topComponent checked (RayFaceAccounting.gapSegment order injective a) =
        Segment.topComponent checked (RayFaceAccounting.gapSegment order injective b))
    {c : Fin word.length} (ray : (word.get c).switchWalls = true)
    (internalRay : blocks.index c.castSucc = blocks.index c.succ)
    (small : AtMostThree blocks.index (blocks.index c.castSucc))
    {j k : Fin word.length} (jCross : blocks.index j.castSucc ≠ blocks.index j.succ)
    (internalLeft : blocks.index c.castSucc = blocks.index k.castSucc)
    (internalRight : blocks.index c.castSucc = blocks.index k.succ)
    {p : Gap word} (port : p = j.castSucc ∨ p = j.succ) (inComponent : blocks.index c.castSucc = blocks.index p)
    (sameSide : j.val % 2 = k.val % 2)
    (coord : Wall word.length → Nat)
    (ordered : ∀ g, blocks.index c.castSucc = blocks.index g → coord (false, g) < coord (true, g))
    (contains : ∀ {a b}, blocks.index c.castSucc = blocks.index a →
      blocks.index c.castSucc = blocks.index b → GapOverlap x a b →
      height (gapRun word a) < height (gapRun word b) →
      InsideTunnel (coordinateInterval coord a) (coordinateInterval coord b))
    (a b : Bool) :
    ¬ TunnelWallOrder.BetweenWalls (coord (link word.get k a).1)
      (coord (link word.get k a).2) (coord (b, p)) := by
  cases switch : (word.get k).switchWalls
  · exact (different_side_from_internal_turn_of_ray_component blocks order injective checked top ray internalRay
      small jCross switch internalLeft internalRight port inComponent sameSide).elim
  · have ne : j ≠ k := fun eq => jCross (eq ▸ internalLeft.symm.trans internalRight)
    obtain ⟨ll, lr, rl, rr⟩ := TunnelWallOrder.separated_cuts ne sameSide
    have leftNe : p ≠ k.castSucc := fun eq => port.elim (fun i => ll (i.symm.trans eq)) (fun i => rl (i.symm.trans eq))
    have rightNe : p ≠ k.succ := fun eq => port.elim (fun i => lr (i.symm.trans eq)) (fun i => rr (i.symm.trans eq))
    have smallK : AtMostThree blocks.index (blocks.index k.castSucc) := internalLeft ▸ small
    have through := third_gap_through_internal_ray blocks order injective checked top switch
      (internalLeft.symm.trans internalRight) smallK (internalLeft.symm.trans inComponent) leftNe rightNe
    have matched := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp checked).1).2
    have lowLeft := RayStationStack.through_higher order injective matched switch through
    have lowRight := (congrArg height (ray_same_run k switch)).symm.trans_lt lowLeft
    have insideLeft := contains internalLeft inComponent
      (gap_overlap_at_end through (order.gaps k.castSucc) (Or.inr rfl)).symm lowLeft
    have insideRight := contains internalRight inComponent
      (gap_overlap_at_end through (order.gaps k.succ) (Or.inl rfl)).symm lowRight
    have orderLeft := ordered k.castSucc internalLeft
    have orderRight := ordered k.succ internalRight
    cases a <;> cases b <;>
      simp only [link, switch, Bool.xor_true, Bool.not_false, Bool.not_true, TunnelWallOrder.BetweenWalls,
        InsideTunnel, coordinateInterval] at insideLeft insideRight ⊢ <;> omega


private def rayWalls (firstBelow : Bool) (p : Wall 2) : Nat :=
  let intervals : List (Nat × Nat) :=
    [(0, 5), if firstBelow then (1, 2) else (3, 4), if firstBelow then (3, 4) else (1, 2)]
  wallOf (intervals.get p.2) p.1

private instance (a b : Nat × Nat) : Decidable (InsideTunnel a b) := by
  unfold InsideTunnel
  infer_instance

private instance (a b : Nat × Nat) : Decidable (BelowTunnel a b) := by
  unfold BelowTunnel
  infer_instance

private instance (a b : Nat × Nat) : Decidable (LaminarTunnels a b) := by
  unfold LaminarTunnels
  infer_instance

private theorem rayWalls_valid (side : Bool) :
    Function.Injective (rayWalls side) ∧
    (∀ g : Fin 3, rayWalls side (false, g) < rayWalls side (true, g)) ∧
    (∀ a b : Fin 3, a ≠ b → LaminarTunnels
      (coordinateInterval (rayWalls side) a) (coordinateInterval (rayWalls side) b)) ∧
    InsideTunnel (coordinateInterval (rayWalls side) 1) (coordinateInterval (rayWalls side) 0) ∧
    InsideTunnel (coordinateInterval (rayWalls side) 2) (coordinateInterval (rayWalls side) 0) ∧
    (if side then BelowTunnel (coordinateInterval (rayWalls side) 1) (coordinateInterval (rayWalls side) 2)
      else BelowTunnel (coordinateInterval (rayWalls side) 2) (coordinateInterval (rayWalls side) 1)) := by
  unfold Function.Injective
  cases side <;> decide

/-- A component of at most three gaps containing an internal ray
admits a local order for assembly. The two ray tunnels are disjoint
inside the third, and every joining wall is exposed. -/
theorem exists_local_wall_order_of_three_gap_component_with_ray
    (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (checked : check (drawWord x height) = true)
    (top : ∀ a b : Gap word, blocks.index a = blocks.index b ↔
      Segment.topComponent checked (RayFaceAccounting.gapSegment order injective a) =
        Segment.topComponent checked (RayFaceAccounting.gapSegment order injective b))
    {c : Fin word.length} (ray : (word.get c).switchWalls = true)
    (internal : blocks.index c.castSucc = blocks.index c.succ)
    (small : AtMostThree blocks.index (blocks.index c.castSucc)) :
    Nonempty (blocks.LocalWallOrder height (blocks.index c.castSucc)) := by
  obtain ⟨g, through⟩ := through_gap_of_internal_ray blocks order injective checked top ray internal
  let component := blocks.index c.castSucc
  let columns := blocks.columns component
  let a := c.castSucc
  let b := c.succ
  have aMem : a ∈ columns := (blocks.mem_columns).mpr rfl
  have bMem : b ∈ columns := (blocks.mem_columns).mpr internal
  have gMem : g ∈ columns := (blocks.mem_columns).mpr
    (blocks.overlaps (gap_overlap_at_end through (order.gaps c.castSucc) (Or.inr rfl)).symm)
  have matched := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp checked).1).2
  have leftLow := RayStationStack.through_higher order injective matched ray through
  have heightsEq := congrArg height (ray_same_run c ray)
  have rightLow := heightsEq.symm.trans_lt leftLow
  have aNe : a ≠ g := fun eq => leftLow.ne (congrArg (fun q => height (gapRun word q)) eq)
  have bNe : b ≠ g := fun eq => rightLow.ne (congrArg (fun q => height (gapRun word q)) eq)
  have exhausted {p : Gap word} (mem : p ∈ columns) : p = a ∨ p = b ∨ p = g :=
    small rfl (ends_distinct c) aNe bNe internal (blocks.mem_columns.mp gMem) (blocks.mem_columns.mp mem)
  let position (p : Gap word) : Fin 3 := if p = g then 0 else if p = a then 1 else 2
  have atA : position a = 1 := by simp [position, aNe]
  have atB : position b = 2 := by simp [position, bNe, (ends_distinct c).symm, b, a]
  have atG : position g = 0 := by simp [position]
  have distinctPosition : Set.InjOn position {p | p ∈ columns} := by
    intro p pMem q qMem eq
    rcases exhausted pMem with rfl | rfl | rfl <;> rcases exhausted qMem with rfl | rfl | rfl <;>
      simp [atA, atB, atG] at eq ⊢
  let below := (word.get c == .north) ^^ tunnelPhase first word.get c.castSucc
  let coords (p : Wall word.length) := rayWalls below (p.1, position p.2)
  obtain ⟨unique, ordered, laminar, innerA, innerB, separated⟩ := rayWalls_valid below
  have interval (v : Gap word) :
      coordinateInterval coords v = coordinateInterval (rayWalls below) (position v) := rfl
  have nested {i j : Gap word} (iMem : i ∈ columns) (jMem : j ∈ columns)
      (lt : height (gapRun word i) < height (gapRun word j)) :
      InsideTunnel (coordinateInterval coords i) (coordinateInterval coords j) := by
    rcases exhausted iMem with rfl | rfl | rfl <;> rcases exhausted jMem with rfl | rfl | rfl <;>
      (try dsimp only [a, b] at lt) <;> first
      | exact False.elim (by omega)
      | simpa only [interval, atA, atG] using innerA
      | simpa only [interval, atB, atG] using innerB
  have rayStep : TunnelStep (word.get c) (tunnelPhase first word.get c.castSucc)
      (coordinateInterval coords c.castSucc) (coordinateInterval coords c.succ) := by
    change TunnelStep (word.get c) (tunnelPhase first word.get c.castSucc)
      (coordinateInterval coords a) (coordinateInterval coords b)
    rw [interval, interval, atA, atB]
    unfold below at separated ⊢
    cases kind : word.get c with
    | north =>
      have cmp : (Junction.north == Junction.north) = true := rfl
      cases phase : tunnelPhase first word.get c.castSucc <;>
        simpa only [kind, phase, cmp, Bool.xor_false, Bool.xor_true, Bool.not_true,
          Bool.false_eq_true, ↓reduceIte, TunnelStep] using separated
    | south =>
      have cmp : (Junction.south == Junction.north) = false := rfl
      cases phase : tunnelPhase first word.get c.castSucc <;>
        simpa only [kind, phase, cmp, Bool.xor_false, Bool.xor_true, Bool.not_false,
          Bool.false_eq_true, ↓reduceIte, TunnelStep] using separated
    | east => rw [kind] at ray; cases ray
    | west => rw [kind] at ray; cases ray
  have step (j : Fin word.length) (keep : RetainedCut columns j) :
      TunnelStep (word.get j) (tunnelPhase first word.get j.castSucc)
        (coordinateInterval coords j.castSucc) (coordinateInterval coords j.succ) := by
    cases switch : (word.get j).switchWalls
    · cases kind : word.get j with
      | north => rw [kind] at switch; cases switch
      | south => rw [kind] at switch; cases switch
      | east => exact nested keep.2 keep.1 (order.east j kind)
      | west => exact nested keep.1 keep.2 (order.west j kind)
    · have sameHeight := congrArg height (ray_same_run j switch)
      have eq : j = c := by
        rcases exhausted keep.1 with left | left | left <;> rcases exhausted keep.2 with right | right | right
        · exact (ends_distinct j (left.trans right.symm)).elim
        · exact Fin.ext (congrArg (fun p : Gap word => p.val) left)
        · rw [left, right] at sameHeight
          exact (leftLow.ne sameHeight).elim
        · have lv := congrArg Fin.val left
          have rv := congrArg Fin.val right
          change j.val = c.val + 1 at lv
          change j.val + 1 = c.val at rv
          omega
        · exact (ends_distinct j (left.trans right.symm)).elim
        · rw [left, right] at sameHeight
          exact (rightLow.ne sameHeight).elim
        · rw [left, right] at sameHeight
          exact (leftLow.ne' sameHeight).elim
        · rw [left, right] at sameHeight
          exact (rightLow.ne' sameHeight).elim
        · exact (ends_distinct j (left.trans right.symm)).elim
      subst j
      exact rayStep
  let partialOrder : PartialWallOrder first word.get columns := {
    coord := coords
    distinct := by
      intro p hp q hq eq
      have same := unique eq
      exact Prod.ext (congrArg (fun w : Wall 2 => w.1) same)
        (distinctPosition hp hq (congrArg (fun w : Wall 2 => w.2) same))
    ordered := fun v _ => ordered (position v)
    laminar := by
      intro i j hi hj ne
      rw [interval, interval]
      exact laminar _ _ (fun eq => ne (distinctPosition hi hj eq))
    step := step
    links := by
      intro j k hj hk ne side _ _
      obtain ⟨ll, lr, rl, rr⟩ := TunnelWallOrder.separated_cuts ne side
      have fiber {v} (mem : v ∈ columns) := blocks.mem_columns.mp mem
      have choices := small (fiber hj.1).symm (ends_distinct j) ll rl
        ((fiber hj.1).symm.trans (fiber hj.2)) ((fiber hj.1).symm.trans (fiber hk.1))
        ((fiber hj.1).symm.trans (fiber hk.2))
      exact (choices.elim lr.symm (fun h => h.elim rr.symm (ends_distinct k).symm)).elim }
  refine ⟨⟨partialOrder, fun hi hj _ lt => nested hi hj lt, ?_⟩⟩
  intro j joins p port mem a k retained side v
  exact joining_port_exposed_in_three_gap_ray_component blocks order injective checked top ray internal small joins
    (blocks.mem_columns.mp retained.1) (blocks.mem_columns.mp retained.2) port (blocks.mem_columns.mp mem) side.symm
    coords (fun g _ => ordered (position g))
    (fun hi hj _ lt => nested (blocks.mem_columns.mpr hi) (blocks.mem_columns.mpr hj) lt) v a

end MapFolding.ComponentAssembly
