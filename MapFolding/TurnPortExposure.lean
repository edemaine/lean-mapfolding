import MapFolding.ThreeGapRayOrders
import MapFolding.ValleyObstruction

/-! A joining port at an intermediate height cannot overlap both gaps
of a same-side turn in a component of three gaps. -/

namespace MapFolding.ComponentAssembly

open GluingCandidate RayDiagram StackAssembly TunnelWallOrder

variable {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
variable {first : Bool} (blocks : Blocks first x)

private theorem different_side_of_shared_gap {g : Gap word} {j k : Fin word.length}
    (jAt : GapIncident g j) (kAt : GapIncident g k) (ne : j ≠ k) : j.val % 2 ≠ k.val % 2 := by
  intro same
  obtain ⟨ll, lr, rl, rr⟩ := TunnelWallOrder.separated_cuts ne same
  rcases jAt with rfl | rfl <;> rcases kAt with eq | eq
  · exact ll eq
  · exact lr eq
  · exact rl eq
  · exact rr eq

private theorem distinct_incident_abscissas (order : WordDrawingOrder x height)
    (injective : Function.Injective height)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true)
    {g : Gap word} {j k : Fin word.length} (jAt : GapIncident g j) (kAt : GapIncident g k) (ne : j ≠ k) :
    x (markerPoint j) ≠ x (markerPoint k) := by
  intro eq
  have parity := RayStationStack.coincident_point_parity order injective stations checked eq
  change (j.val + 1) % 2 = (k.val + 1) % 2 at parity
  exact different_side_of_shared_gap jAt kAt ne (by omega)

private theorem endpoints_ne (j : Fin word.length) : j.castSucc ≠ j.succ := by
  intro eq
  have val := congrArg (fun g : Gap word => g.val) eq
  change j.val = j.val + 1 at val
  omega

private theorem separator_rays_overlap_at_ends (order : WordDrawingOrder x height)
    {j k : Fin word.length} (rayJ : (word.get j).switchWalls = true)
    (rayK : (word.get k).switchWalls = true) (aligned : x (markerPoint j) = x (markerPoint k)) :
    GapOverlap x (leftTunnelColumn word j) (leftTunnelColumn word k) ∧
      GapOverlap x (rightTunnelColumn word j) (rightTunnelColumn word k) := by
  obtain ⟨jLeft, jRight⟩ := adjacent_ray_gaps j rayJ
  obtain ⟨kLeft, kRight⟩ := adjacent_ray_gaps k rayK
  constructor
  · have jWidth := order.gaps (leftTunnelColumn word j)
    have kWidth := order.gaps (leftTunnelColumn word k)
    simp only [GapOverlap, jLeft, kLeft, ← aligned] at jWidth kWidth ⊢
    exact ⟨jWidth, kWidth⟩
  · have jWidth := order.gaps (rightTunnelColumn word j)
    have kWidth := order.gaps (rightTunnelColumn word k)
    simp only [GapOverlap, jRight, kRight, ← aligned] at jWidth kWidth ⊢
    exact ⟨kWidth, jWidth⟩

private theorem internal_end_of_joining_port_overlaps_turn
    (ordered : ∀ g, x (gapLeft word g) < x (gapRight word g))
    {j k : Fin word.length} {p : Gap word} (port : GapIncident p j)
    (sep : DiagramSeparator x (x (markerPoint j)))
    (outside : x (markerPoint k) < x (gapLeft word p) ∨ x (gapRight word p) < x (markerPoint k))
    (overlapLeft : GapOverlap x p k.castSucc) (overlapRight : GapOverlap x p k.succ) :
    (x (markerPoint j) = x (gapRight word p) ∧
      (x (gapLeft word k.castSucc) < x (gapLeft word p) ∧ x (gapLeft word p) < x (gapRight word k.castSucc)) ∧
      (x (gapLeft word k.succ) < x (gapLeft word p) ∧ x (gapLeft word p) < x (gapRight word k.succ))) ∨
    (x (markerPoint j) = x (gapLeft word p) ∧
      (x (gapLeft word k.castSucc) < x (gapRight word p) ∧ x (gapRight word p) < x (gapRight word k.castSucc)) ∧
      (x (gapLeft word k.succ) < x (gapRight word p) ∧ x (gapRight word p) < x (gapRight word k.succ))) := by
  have jEnd := marker_at_end_of_incident_gap (x := x) port
  have kLeft := marker_at_end_of_incident_gap (x := x) (g := k.castSucc) (j := k) (Or.inl rfl)
  have kRight := marker_at_end_of_incident_gap (x := x) (g := k.succ) (j := k) (Or.inr rfl)
  have clearL := sep.separated k.castSucc
  have width := ordered p
  unfold GapOverlap at overlapLeft overlapRight
  omega

/-- If a gap has only one incident junction and that junction crosses
a separator, reaching any other gap on its side requires a second crossing. -/
private theorem exists_other_crossing_of_terminal_port {atX : Nat}
    {j : Fin word.length} {p q : Gap word} (port : GapIncident p j)
    (only : ∀ t, GapIncident p t → t = j)
    (crosses : joinsBlocks (DiagramSeparator.rightBlock x atX) j)
    (same : DiagramSeparator.rightBlock x atX p = DiagramSeparator.rightBlock x atX q) (ne : p ≠ q) :
    ∃ t : Fin word.length, t ≠ j ∧ joinsBlocks (DiagramSeparator.rightBlock x atX) t := by
  classical
  by_contra none
  let side := DiagramSeparator.rightBlock x atX
  let moved (g : Gap word) := if g = p then !side g else side g
  have flip {a b : Bool} (different : a ≠ b) : (!a) = b := by
    cases a <;> cases b <;> simp_all
  have step (t : Fin word.length) : moved t.castSucc = moved t.succ := by
    by_cases eq : t = j
    · subst t
      rcases port with rfl | rfl
      · simpa only [moved, ite_eq_left rfl, ite_eq_right (endpoints_ne j).symm] using flip crosses
      · simpa only [moved, ite_eq_left rfl, ite_eq_right (endpoints_ne j)] using (flip (Ne.symm crosses)).symm
    · have noLeft : t.castSucc ≠ p := fun eq' => eq (only t (Or.inl eq'.symm))
      have noRight : t.succ ≠ p := fun eq' => eq (only t (Or.inr eq'.symm))
      have stays : side t.castSucc = side t.succ := by_contradiction (fun away => none ⟨t, eq, away⟩)
      simpa only [moved, ite_eq_right noLeft, ite_eq_right noRight] using stays
  have constant (g : Gap word) : moved 0 = moved g := by
    induction g using Fin.induction with
    | zero => rfl
    | succ k ih => exact ih.trans (step k)
  have absurd := (constant p).symm.trans (constant q)
  simp only [moved, ite_eq_left rfl, ite_eq_right ne.symm] at absurd
  change side p = side q at same
  rw [← same] at absurd
  cases h : side p <;> simp [side, h] at absurd

/-- If a joining port and a turn use the same folded side in a
three-gap component, the port cannot overlap both turn gaps while
lying strictly between their heights. -/
theorem no_middle_port_overlapping_both_turn_gaps
    (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true)
    {j k : Fin word.length} (jCross : blocks.index j.castSucc ≠ blocks.index j.succ)
    (turn : (word.get k).switchWalls = false)
    (sameSide : j.val % 2 = k.val % 2) {p : Gap word} (port : GapIncident p j)
    (aHere : blocks.index p = blocks.index k.castSucc) (bHere : blocks.index p = blocks.index k.succ)
    (small : AtMostThree blocks.index (blocks.index p))
    (overlapLeft : GapOverlap x p k.castSucc) (overlapRight : GapOverlap x p k.succ) :
    ¬ (min (height (gapRun word k.castSucc)) (height (gapRun word k.succ)) < height (gapRun word p) ∧
      height (gapRun word p) < max (height (gapRun word k.castSucc)) (height (gapRun word k.succ))) := by
  intro between
  obtain ⟨ray, sep, _⟩ := blocks.atBoundary j jCross
  have isStation : IsStation word (markerPoint k) := by
    have index : (markerPoint k).val - 1 = k.val := by simp [markerPoint]
    rw [IsStation, index, List.getElem?_eq_getElem k.isLt]
    change word[k.val].switchWalls = false at turn
    cases kind : word[k.val] <;> simp [kind, Junction.switchWalls] at turn ⊢
  have notStation := markerPoint_not_station ((switchWalls_eq_isRay j).symm.trans ray)
  have different : x (markerPoint j) ≠ x (markerPoint k) :=
    fun eq => notStation (stations isStation eq.symm ▸ isStation)
  have simple := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp checked).1).1
  have clear := (simpleCenterline_drawWord_iff_of_order order injective stations).mp simple
  have outside := (RayStationStack.inside_or_outside_incident_gap order injective stations checked different
    sameSide port).resolve_left (fun through => by
      have lowOrHigh := height_outside_turn_of_through order injective stations clear turn through
      rcases lowOrHigh with ⟨la, lb⟩ | ⟨la, lb⟩ <;> omega)
  have endGeometry := internal_end_of_joining_port_overlaps_turn order.gaps port sep outside overlapLeft overlapRight
  have exhaust {q : Gap word} (same : blocks.index q = blocks.index p) :
      q = p ∨ q = k.castSucc ∨ q = k.succ := by
    have aNe : p ≠ k.castSucc := by
      intro eq
      rw [eq] at between
      omega
    have bNe : p ≠ k.succ := by
      intro eq
      rw [eq] at between
      omega
    exact small rfl aNe bNe (endpoints_ne k) aHere bHere same.symm
  have only (t : Fin word.length) (h : GapIncident p t) : t = j := by
    by_contra ne
    have distinct := distinct_incident_abscissas order injective stations checked port h (fun eq => ne eq.symm)
    have tEnd := marker_at_end_of_incident_gap (x := x) h
    have inside : InGap x (markerPoint t) k.castSucc ∧ InGap x (markerPoint t) k.succ := by
      unfold InGap
      rcases endGeometry with ⟨atJ, ⟨lA, hA⟩, ⟨lB, hB⟩⟩ | ⟨atJ, ⟨lA, hA⟩, ⟨lB, hB⟩⟩ <;> omega
    obtain ⟨q, atQ, qNe⟩ : ∃ q : Gap word, GapIncident q t ∧ q ≠ p := by
      rcases h with rfl | rfl
      · exact ⟨t.succ, Or.inr rfl, (endpoints_ne t).symm⟩
      · exact ⟨t.castSucc, Or.inl rfl, endpoints_ne t⟩
    have sameBlock : blocks.index q = blocks.index p := by
      by_contra apart
      have crosses : blocks.index t.castSucc ≠ blocks.index t.succ := by
        intro eq
        apply apart
        rcases atQ with eqQ | eqQ <;> rcases h with eqP | eqP
        · exact eqQ.trans eqP.symm |> congrArg blocks.index
        · exact (congrArg blocks.index eqQ).trans (eq.trans (congrArg blocks.index eqP.symm))
        · exact (congrArg blocks.index eqQ).trans (eq.symm.trans (congrArg blocks.index eqP.symm))
        · exact eqQ.trans eqP.symm |> congrArg blocks.index
      have separates := (blocks.atBoundary t crosses).2.1.separated k.castSucc
      exact separates.elim inside.1.2.not_ge inside.1.1.not_ge
    have qEnd := marker_at_end_of_incident_gap (x := x) atQ
    rcases (exhaust sameBlock).resolve_left qNe with rfl | rfl
    · exact qEnd.elim inside.1.1.ne' inside.1.2.ne
    · exact qEnd.elim inside.2.1.ne' inside.2.2.ne
  have same : DiagramSeparator.rightBlock x (x (markerPoint j)) p =
      DiagramSeparator.rightBlock x (x (markerPoint j)) k.castSucc := by
    have width := order.gaps p
    have separated := sep.separated k.castSucc
    rcases endGeometry with ⟨atJ, inside, _⟩ | ⟨atJ, inside, _⟩
    · have pLeft : ¬ x (markerPoint j) ≤ x (gapLeft word p) := by omega
      have aLeft : ¬ x (markerPoint j) ≤ x (gapLeft word k.castSucc) := by omega
      simp [DiagramSeparator.rightBlock, pLeft, aLeft]
    · have pRight : x (markerPoint j) ≤ x (gapLeft word p) := atJ.le
      have aRight : x (markerPoint j) ≤ x (gapLeft word k.castSucc) := by omega
      simp [DiagramSeparator.rightBlock, pRight, aRight]
  have portNe : p ≠ k.castSucc := fun eq => by rw [eq] at between; omega
  have joins := sep.joinsBlocks_iff.mpr ⟨ray, rfl⟩
  obtain ⟨t, tNe, crosses⟩ := exists_other_crossing_of_terminal_port port only joins same portNe
  obtain ⟨rayT, atX⟩ := sep.joinsBlocks_iff.mp crosses
  obtain ⟨overlapL, overlapR⟩ := separator_rays_overlap_at_ends order ray rayT atX.symm
  have jPort : p = leftTunnelColumn word j ∨ p = rightTunnelColumn word j := by
    cases dir : goingRight word j.val <;> simpa [GapIncident, leftTunnelColumn, rightTunnelColumn, dir, or_comm] using port
  obtain ⟨q, qAt, qIn⟩ : ∃ q : Gap word, GapIncident q t ∧ blocks.index q = blocks.index p := by
    rcases jPort with rfl | rfl
    · refine ⟨leftTunnelColumn word t, ?_, (blocks.overlaps overlapL).symm⟩
      cases dir : goingRight word t.val <;> simp [GapIncident, leftTunnelColumn, dir]
    · refine ⟨rightTunnelColumn word t, ?_, (blocks.overlaps overlapR).symm⟩
      cases dir : goingRight word t.val <;> simp [GapIncident, rightTunnelColumn, dir]
  have qNe : q ≠ p := fun eq => tNe (only t (eq ▸ qAt))
  have kAt : GapIncident q k := (exhaust qIn).resolve_left qNe
  have tSide := (RayStationStack.aligned_agree order injective stations checked rayT ray atX).2
  have differentCut : t ≠ k := fun eq => (by decide : true ≠ false) ((eq ▸ rayT).symm.trans turn)
  exact different_side_of_shared_gap qAt kAt differentCut (tSide.trans sameSide)


theorem travel_reverses_at_turn {j : Fin word.length} (turn : (word.get j).switchWalls = false) :
    goingRight word j.succ.val = !goingRight word j.castSucc.val := by
  have notRay : (toRay word[j.val]).isSome = false := (switchWalls_eq_isRay j).symm.trans turn
  have step := runNumber_step j.isLt
  simp only [notRay, Bool.false_eq_true, ↓reduceIte] at step
  change (runNumber word (j.val + 1) % 2 == 0) = !(runNumber word j.val % 2 == 0)
  rw [step]
  by_cases even : runNumber word j.val % 2 = 0
  · have odd : (runNumber word j.val + 1) % 2 ≠ 0 := by omega
    simp [even, odd]
  · have odd : (runNumber word j.val + 1) % 2 = 0 := by omega
    simp [even, odd]

theorem station_of_turn {j : Fin word.length} (turn : (word.get j).switchWalls = false) :
    IsStation word (markerPoint j) := by
  have index : (markerPoint j).val - 1 = j.val := by simp [markerPoint]
  rw [IsStation, index, List.getElem?_eq_getElem j.isLt]
  change word[j.val].switchWalls = false at turn
  cases h : word[j.val] <;> simp [h, Junction.switchWalls] at turn ⊢

theorem abscissa_ray_ne_turn
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    {j k : Fin word.length} (ray : (word.get j).switchWalls = true) (turn : (word.get k).switchWalls = false) :
    x (markerPoint j) ≠ x (markerPoint k) := by
  intro eq
  have station := station_of_turn turn
  exact markerPoint_not_station ((switchWalls_eq_isRay j).symm.trans ray)
    (stations station eq.symm ▸ station)

private theorem through_opposite_turns_of_two_separators
    (order : WordDrawingOrder x height)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    {l j k r : Fin word.length} (lj : l.succ = j.castSucc) (jk : j.succ = k.castSucc)
    (kr : k.succ = r.castSucc)
    (rayL : (word.get l).switchWalls = true) (rayR : (word.get r).switchWalls = true)
    (turnJ : (word.get j).switchWalls = false) (turnK : (word.get k).switchWalls = false)
    (sepL : DiagramSeparator x (x (markerPoint l))) (sepR : DiagramSeparator x (x (markerPoint r))) :
    InGap x (markerPoint k) j.castSucc ∧ InGap x (markerPoint j) k.succ := by
  have pStart : j.castSucc.castSucc = markerPoint l := congrArg Fin.castSucc lj.symm
  have pEnd : j.castSucc.succ = markerPoint j := rfl
  have qStart : j.succ.castSucc = markerPoint j := rfl
  have qEnd : j.succ.succ = markerPoint k := congrArg Fin.succ jk
  have rStart : k.succ.castSucc = markerPoint k := rfl
  have rEnd : k.succ.succ = markerPoint r := congrArg Fin.succ kr
  have nearL := order.gaps j.castSucc
  have nearR := order.gaps k.succ
  have nearMid := order.gaps j.succ
  have farL := sepL.separated j.succ
  have farR := sepR.separated j.succ
  have notL := abscissa_ray_ne_turn stations rayL turnK
  have notR := abscissa_ray_ne_turn stations rayR turnJ
  have reverseJ := travel_reverses_at_turn turnJ
  have reverseK := travel_reverses_at_turn turnK
  rw [← jk] at reverseK
  cases dir : goingRight word j.castSucc.val
  · have mid : goingRight word j.succ.val = true := by simpa only [dir, Bool.not_false] using reverseJ
    have last : goingRight word k.succ.val = false := by simpa only [mid, Bool.not_true] using reverseK
    simp only [gapLeft, gapRight, dir, mid, last, Bool.false_eq_true, ↓reduceIte,
      pStart, pEnd, qStart, qEnd, rStart, rEnd, InGap] at nearL nearR nearMid farL farR ⊢
    omega
  · have mid : goingRight word j.succ.val = false := by simpa only [dir, Bool.not_true] using reverseJ
    have last : goingRight word k.succ.val = true := by simpa only [mid, Bool.not_false] using reverseK
    simp only [gapLeft, gapRight, dir, mid, last, Bool.false_eq_true, ↓reduceIte,
      pStart, pEnd, qStart, qEnd, rStart, rEnd, InGap] at nearL nearR nearMid farL farR ⊢
    omega

/-- Two consecutive turns toward and then away from a height extreme
cannot have separators at the far ends of both outer gaps. At a valley,
ray matching already forbids the word. At a peak, one of the two lower
gaps would obstruct the connector at the other turn. -/
theorem no_separators_at_both_ends_of_turn_extremum
    (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true)
    {l j k r : Fin word.length} (lj : l.succ = j.castSucc) (jk : j.succ = k.castSucc)
    (kr : k.succ = r.castSucc)
    (rayL : (word.get l).switchWalls = true) (rayR : (word.get r).switchWalls = true)
    (extremum : (word.get j = .east ∧ word.get k = .west) ∨ (word.get j = .west ∧ word.get k = .east))
    (sepL : DiagramSeparator x (x (markerPoint l))) (sepR : DiagramSeparator x (x (markerPoint r))) :
    False := by
  rcases extremum with ⟨east, west⟩ | ⟨west, east⟩
  · have atJ : l.val + 1 = j.val := congrArg Fin.val lj
    have atK : j.val + 1 = k.val := congrArg Fin.val jk
    have atR : k.val + 1 = r.val := congrArg Fin.val kr
    have bound := r.isLt
    have bad : EastWestBetweenRays word := by
      refine ⟨l.val, by omega, rayL, ?_, ?_, ?_⟩
      · simpa only [atJ, List.get_eq_getElem] using east
      · have eq : l.val + 2 = k.val := by omega
        simpa only [eq, List.get_eq_getElem] using west
      · have eq : l.val + 3 = r.val := by omega
        simpa only [eq, List.get_eq_getElem] using rayR
    exact RayDiagram.not_eastWestBetweenRays order injective stations checked bad
  · have turnJ : (word.get j).switchWalls = false := by rw [west]; rfl
    have turnK : (word.get k).switchWalls = false := by rw [east]; rfl
    obtain ⟨left, right⟩ :=
      through_opposite_turns_of_two_separators order stations lj jk kr rayL rayR turnJ turnK sepL sepR
    have simple := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp checked).1).1
    have clear := (simpleCenterline_drawWord_iff_of_order order injective stations).mp simple
    have clearLeft := height_outside_turn_of_through order injective stations clear turnK left
    have clearRight := height_outside_turn_of_through order injective stations clear turnJ right
    have up := order.west j west
    have down := order.east k east
    rw [← jk] at down clearLeft
    rcases clearLeft with ⟨a, b⟩ | ⟨a, b⟩ <;> rcases clearRight with ⟨c, d⟩ | ⟨c, d⟩ <;> omega


/-- Both walls of a third tunnel are exposed at a turn exactly when
being inside the outer tunnel implies being inside the inner tunnel.
This check is independent of the order of disjoint tunnels. -/
theorem walls_exposed_at_turn_iff_of_ordered (coord : Wall word.length → Nat)
    {k : Fin word.length} (turn : (word.get k).switchWalls = false) (p : Gap word)
    (pOrder : coord (false, p) < coord (true, p))
    (leftOrder : coord (false, k.castSucc) < coord (true, k.castSucc))
    (rightOrder : coord (false, k.succ) < coord (true, k.succ))
    (nested : InsideTunnel (coordinateInterval coord (turnInner word.get k))
      (coordinateInterval coord (turnOuter word.get k)))
    (outerLaminar : LaminarTunnels (coordinateInterval coord p)
      (coordinateInterval coord (turnOuter word.get k)))
    (innerLaminar : LaminarTunnels (coordinateInterval coord p)
      (coordinateInterval coord (turnInner word.get k))) :
    (∀ a b, ¬ BetweenWalls (coord (link word.get k a).1)
      (coord (link word.get k a).2) (coord (b, p))) ↔
    (InsideTunnel (coordinateInterval coord p) (coordinateInterval coord (turnOuter word.get k)) →
      InsideTunnel (coordinateInterval coord p) (coordinateInterval coord (turnInner word.get k))) := by
  have test :
      (∀ a b, ¬ BetweenWalls (coord (link word.get k a).1)
        (coord (link word.get k a).2) (coord (b, p))) ↔
      ((¬ BetweenWalls (coord (false, k.castSucc)) (coord (false, k.succ)) (coord (false, p)) ∧
        ¬ BetweenWalls (coord (false, k.castSucc)) (coord (false, k.succ)) (coord (true, p))) ∧
       (¬ BetweenWalls (coord (true, k.castSucc)) (coord (true, k.succ)) (coord (false, p)) ∧
        ¬ BetweenWalls (coord (true, k.castSucc)) (coord (true, k.succ)) (coord (true, p)))) := by
    simp only [link, turn, Bool.xor_false, Bool.forall_bool]
  rw [test]
  cases kind : word.get k with
  | north => rw [kind] at turn; cases turn
  | south => rw [kind] at turn; cases turn
  | east =>
    simp only [turnInner, turnOuter, kind, ↓reduceIte, LaminarTunnels, BelowTunnel, InsideTunnel,
      coordinateInterval, BetweenWalls] at nested outerLaminar innerLaminar ⊢
    omega
  | west =>
    have notEast : word.get k ≠ .east := by rw [kind]; decide
    simp only [turnInner, turnOuter, notEast, ↓reduceIte, LaminarTunnels, BelowTunnel, InsideTunnel,
      coordinateInterval, BetweenWalls] at nested outerLaminar innerLaminar ⊢
    omega

/-- The wall-exposure criterion in a globally ordered coordinate system. -/
theorem walls_exposed_at_turn_iff (coord : Wall word.length → Nat)
    (ordered : ∀ g, coord (false, g) < coord (true, g))
    {k : Fin word.length} (turn : (word.get k).switchWalls = false) (p : Gap word)
    (nested : InsideTunnel (coordinateInterval coord (turnInner word.get k))
      (coordinateInterval coord (turnOuter word.get k)))
    (outerLaminar : LaminarTunnels (coordinateInterval coord p)
      (coordinateInterval coord (turnOuter word.get k)))
    (innerLaminar : LaminarTunnels (coordinateInterval coord p)
      (coordinateInterval coord (turnInner word.get k))) :
    (∀ a b, ¬ BetweenWalls (coord (link word.get k a).1)
      (coord (link word.get k a).2) (coord (b, p))) ↔
    (InsideTunnel (coordinateInterval coord p) (coordinateInterval coord (turnOuter word.get k)) →
      InsideTunnel (coordinateInterval coord p) (coordinateInterval coord (turnInner word.get k))) :=
  walls_exposed_at_turn_iff_of_ordered coord turn p (ordered p) (ordered k.castSucc)
    (ordered k.succ) nested outerLaminar innerLaminar

end MapFolding.ComponentAssembly
