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
  obtain ⟨endJ, startJ⟩ := adjacent_ray_gaps j rayJ
  obtain ⟨endK, startK⟩ := adjacent_ray_gaps k rayK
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
