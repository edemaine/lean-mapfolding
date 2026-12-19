import MapFolding.RayStationStack

/-! Between two rays at different abscissas, only the gaps facing each
other can overlap if neither reaches the other marker. A height constraint
from that overlap can force containment for the gaps farther apart. -/

namespace MapFolding.RayStationStack

open GluingCandidate StackAssembly

variable {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}

private theorem left_column_incident (j : Fin word.length) :
    leftTunnelColumn word j = j.castSucc ∨ leftTunnelColumn word j = j.succ := by
  cases h : goingRight word j.val <;> simp [leftTunnelColumn, h]

private theorem right_column_incident (j : Fin word.length) :
    rightTunnelColumn word j = j.castSucc ∨ rightTunnelColumn word j = j.succ := by
  cases h : goingRight word j.val <;> simp [rightTunnelColumn, h]

private theorem facing_spans_of_crossing_rays (first : Bool)
    (order : RayDiagram.WordDrawingOrder x height) (injective : Function.Injective height)
    (matched : RayDiagram.matchingRays (RayDiagram.drawWord x height) = true)
    (coord : Wall word.length → Nat) (ordered : ∀ g, coord (false, g) < coord (true, g))
    (contains : ∀ {g k}, GapOverlap x g k → height (gapRun word g) < height (gapRun word k) →
      InsideTunnel (coordinateInterval coord g) (coordinateInterval coord k))
    {j k : Fin word.length} (rayJ : (word.get j).switchWalls = true)
    (rayK : (word.get k).switchWalls = true) (before : x (markerPoint j) < x (markerPoint k))
    (stepJ : TunnelStep (word.get j) (tunnelPhase first word.get j.castSucc)
      (coordinateInterval coord j.castSucc) (coordinateInterval coord j.succ))
    (stepK : TunnelStep (word.get k) (tunnelPhase first word.get k.castSucc)
      (coordinateInterval coord k.castSucc) (coordinateInterval coord k.succ))
    {a b : Bool} (crossing : linkCrosses coord (link word.get j a) (link word.get k b)) :
    x (gapRight word (rightTunnelColumn word j)) ≤ x (markerPoint k) ∧
      x (markerPoint j) ≤ x (gapLeft word (leftTunnelColumn word k)) := by
  obtain ⟨_, startJ⟩ := adjacent_ray_gaps j rayJ
  obtain ⟨endK, _⟩ := adjacent_ray_gaps k rayK
  have rightEnd : x (gapRight word (rightTunnelColumn word j)) ≤ x (markerPoint k) := by
    by_contra! far
    have through : InGap x (markerPoint k) (rightTunnelColumn word j) := ⟨startJ.symm ▸ before, far⟩
    exact links_noncrossing_of_ray_tunnel_through_ray first order injective matched coord ordered contains
      rayJ rayK stepJ (right_column_incident j) through a b crossing
  have leftStart : x (markerPoint j) ≤ x (gapLeft word (leftTunnelColumn word k)) := by
    by_contra! far
    have through : InGap x (markerPoint j) (leftTunnelColumn word k) := ⟨far, endK.symm ▸ before⟩
    exact links_noncrossing_of_ray_tunnel_through_ray first order injective matched coord ordered contains
      rayK rayJ stepK (left_column_incident k) through b a
      (by simpa only [linkCrosses, Alternates, or_comm] using crossing)
  exact ⟨rightEnd, leftStart⟩

/-- When two ray links cross, the only possible physical overlap among
their incident gaps is between the two gaps directed toward each other. -/
theorem overlap_only_facing_of_crossing_rays (first : Bool)
    (order : RayDiagram.WordDrawingOrder x height) (injective : Function.Injective height)
    (matched : RayDiagram.matchingRays (RayDiagram.drawWord x height) = true)
    (coord : Wall word.length → Nat) (ordered : ∀ g, coord (false, g) < coord (true, g))
    (contains : ∀ {g k}, GapOverlap x g k → height (gapRun word g) < height (gapRun word k) →
      InsideTunnel (coordinateInterval coord g) (coordinateInterval coord k))
    {j k : Fin word.length} (rayJ : (word.get j).switchWalls = true)
    (rayK : (word.get k).switchWalls = true) (before : x (markerPoint j) < x (markerPoint k))
    (stepJ : TunnelStep (word.get j) (tunnelPhase first word.get j.castSucc)
      (coordinateInterval coord j.castSucc) (coordinateInterval coord j.succ))
    (stepK : TunnelStep (word.get k) (tunnelPhase first word.get k.castSucc)
      (coordinateInterval coord k.castSucc) (coordinateInterval coord k.succ))
    {a b : Bool} (crossing : linkCrosses coord (link word.get j a) (link word.get k b))
    {p q : Fin (word.length + 1)}
    (atJ : p = leftTunnelColumn word j ∨ p = rightTunnelColumn word j)
    (atK : q = leftTunnelColumn word k ∨ q = rightTunnelColumn word k) (overlap : GapOverlap x p q) :
    p = rightTunnelColumn word j ∧ q = leftTunnelColumn word k := by
  obtain ⟨endJ, _⟩ := adjacent_ray_gaps j rayJ
  obtain ⟨_, startK⟩ := adjacent_ray_gaps k rayK
  obtain ⟨rightEnd, leftStart⟩ := facing_spans_of_crossing_rays first order injective matched
    coord ordered contains rayJ rayK before stepJ stepK crossing
  have leftEndJ := congrArg x endJ
  have rightStartK := congrArg x startK
  rcases atJ with rfl | rfl <;> rcases atK with rfl | rfl
  · unfold GapOverlap at overlap
    omega
  · unfold GapOverlap at overlap
    omega
  · exact ⟨rfl, rfl⟩
  · unfold GapOverlap at overlap
    omega

private theorem gap_ends_opposite (g : Fin (word.length + 1)) :
    (gapLeft word g).val % 2 ≠ (gapRight word g).val % 2 := by
  cases travel : goingRight word g.val <;>
    simp only [gapLeft, gapRight, travel, Fin.val_castSucc, Fin.val_succ, Bool.false_eq_true, ↓reduceIte] <;>
    omega

/-- Crossing same-side rays have an opposite-side word point strictly
between their abscissas at each far end of the two facing gaps. If
those gaps overlap, the two intervening abscissas are distinct. -/
theorem opposite_points_between_of_crossing_rays (first : Bool)
    (order : RayDiagram.WordDrawingOrder x height) (injective : Function.Injective height)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : RayDiagram.check (RayDiagram.drawWord x height) = true)
    (coord : Wall word.length → Nat) (ordered : ∀ g, coord (false, g) < coord (true, g))
    (contains : ∀ {g k}, GapOverlap x g k → height (gapRun word g) < height (gapRun word k) →
      InsideTunnel (coordinateInterval coord g) (coordinateInterval coord k))
    {j k : Fin word.length} (rayJ : (word.get j).switchWalls = true)
    (rayK : (word.get k).switchWalls = true) (before : x (markerPoint j) < x (markerPoint k))
    (sameSide : j.val % 2 = k.val % 2)
    (stepJ : TunnelStep (word.get j) (tunnelPhase first word.get j.castSucc)
      (coordinateInterval coord j.castSucc) (coordinateInterval coord j.succ))
    (stepK : TunnelStep (word.get k) (tunnelPhase first word.get k.castSucc)
      (coordinateInterval coord k.castSucc) (coordinateInterval coord k.succ))
    {a b : Bool} (crossing : linkCrosses coord (link word.get j a) (link word.get k b)) :
    let p := gapLeft word (leftTunnelColumn word k)
    let q := gapRight word (rightTunnelColumn word j)
    (x (markerPoint j) < x p ∧ x p < x (markerPoint k) ∧
      p.val % 2 ≠ (markerPoint j).val % 2) ∧
    (x (markerPoint j) < x q ∧ x q < x (markerPoint k) ∧
      q.val % 2 ≠ (markerPoint j).val % 2) ∧
    (GapOverlap x (rightTunnelColumn word j) (leftTunnelColumn word k) ↔ x p < x q) := by
  let p := gapLeft word (leftTunnelColumn word k)
  let q := gapRight word (rightTunnelColumn word j)
  have matched := (RayDiagram.geometryValid_of_check checked).2
  obtain ⟨rightEnd, leftStart⟩ := facing_spans_of_crossing_rays first order injective matched
    coord ordered contains rayJ rayK before stepJ stepK crossing
  obtain ⟨_, startJ⟩ := adjacent_ray_gaps j rayJ
  obtain ⟨endK, _⟩ := adjacent_ray_gaps k rayK
  have parity : (markerPoint j).val % 2 = (markerPoint k).val % 2 := by
    change (j.val + 1) % 2 = (k.val + 1) % 2
    omega
  have pOpp : p.val % 2 ≠ (markerPoint j).val % 2 := by
    rw [parity, ← endK]
    exact gap_ends_opposite _
  have qOpp : q.val % 2 ≠ (markerPoint j).val % 2 := by
    rw [← startJ]
    exact (gap_ends_opposite _).symm
  have pLo : x (markerPoint j) < x p := lt_of_le_of_ne leftStart
    (fun eq => pOpp (coincident_point_parity order injective stations checked eq.symm))
  have qHi : x q < x (markerPoint k) := lt_of_le_of_ne rightEnd
    (fun eq => qOpp ((coincident_point_parity order injective stations checked eq).trans parity.symm))
  have pHi : x p < x (markerPoint k) := endK ▸ order.gaps (leftTunnelColumn word k)
  have qLo : x (markerPoint j) < x q := startJ ▸ order.gaps (rightTunnelColumn word j)
  refine ⟨⟨pLo, pHi, pOpp⟩, ⟨qLo, qHi, qOpp⟩, ?_⟩
  unfold GapOverlap
  rw [startJ, endK]
  exact ⟨And.right, fun between => ⟨before, between⟩⟩

/-- A ray inside a turn's inner tunnel cannot cross either of the
turn's links. Overlap nesting forces this containment when that inner
tunnel passes through the ray abscissa. -/
theorem links_noncrossing_of_turn_inner_through_ray (first : Bool)
    (order : RayDiagram.WordDrawingOrder x height) (injective : Function.Injective height)
    (matched : RayDiagram.matchingRays (RayDiagram.drawWord x height) = true)
    (coord : Wall word.length → Nat) (ordered : ∀ g, coord (false, g) < coord (true, g))
    (contains : ∀ {g k}, GapOverlap x g k → height (gapRun word g) < height (gapRun word k) →
      InsideTunnel (coordinateInterval coord g) (coordinateInterval coord k))
    {j k : Fin word.length} (turn : (word.get j).switchWalls = false)
    (ray : (word.get k).switchWalls = true)
    (step : TunnelStep (word.get j) (tunnelPhase first word.get j.castSucc)
      (coordinateInterval coord j.castSucc) (coordinateInterval coord j.succ))
    (passes : InGap x (markerPoint k) (TunnelWallOrder.turnInner word.get j))
    (a b : Bool) : ¬ linkCrosses coord (link word.get j a) (link word.get k b) := by
  have higher := through_higher order injective matched ray passes
  have left := contains (RayDiagram.gap_overlap_at_end passes (order.gaps k.castSucc) (Or.inr rfl)).symm higher
  have right := contains (RayDiagram.gap_overlap_at_end passes (order.gaps k.succ) (Or.inl rfl)).symm
    (by rwa [← ray_same_run k ray])
  have leftOrdered := ordered k.castSucc
  have rightOrdered := ordered k.succ
  change (word[j.val]).switchWalls = false at turn
  change (word[k.val]).switchWalls = true at ray
  cases kind : word[j.val] <;> simp [kind, Junction.switchWalls] at turn
  all_goals
    simp [kind, TunnelStep, TunnelWallOrder.turnInner, InsideTunnel, coordinateInterval] at step left right
    have noSwitch : (word.get j).switchWalls = false := by
      change word[j.val].switchWalls = false
      rw [kind]
      rfl
    have switch : (word.get k).switchWalls = true := ray
    cases a <;> cases b <;> intro crossed
    all_goals
      simp only [linkCrosses, link, noSwitch, switch, Bool.xor_false, Bool.false_xor, Bool.true_xor,
        Bool.not_true, Alternates, Nat.min_def, Nat.max_def] at crossed
      split_ifs at crossed <;> omega

/-- An overlap that puts the facing gap of the second ray inside the
first ray forces the other gap of the second ray inside one of the first
ray's two tunnels as well. The latter containment needs no overlap. -/
theorem other_gap_inside_of_facing_ray_overlap {first : Bool}
    (layout : TunnelWallOrder first word.get) (contains : RespectsTunnelNesting layout x height)
    {j k : Fin word.length} (ray : (word.get j).switchWalls = true)
    (different : j ≠ k) (parity : j.val % 2 = k.val % 2)
    (overlap : GapOverlap x (leftTunnelColumn word k) (rightTunnelColumn word j))
    (below : height (gapRun word (leftTunnelColumn word k)) < height (gapRun word (rightTunnelColumn word j))) :
    InsideTunnel (wallInterval layout.wallRank (rightTunnelColumn word k))
      (wallInterval layout.wallRank (leftTunnelColumn word j)) ∨
    InsideTunnel (wallInterval layout.wallRank (rightTunnelColumn word k))
      (wallInterval layout.wallRank (rightTunnelColumn word j)) := by
  have inside := contains _ _ below overlap
  have same := TunnelWallOrder.ray_interiors_iff_of_noncrossing different parity ray layout.ordered
    layout.laminar (layout.step j) (layout.links j k different parity)
  cases travelJ : goingRight word j.val <;> cases travelK : goingRight word k.val <;>
    simp only [leftTunnelColumn, rightTunnelColumn, travelJ, travelK, Bool.false_eq_true, ↓reduceIte] at inside ⊢ <;>
    tauto

end MapFolding.RayStationStack
