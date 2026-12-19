import MapFolding.ComponentWallOrder
import MapFolding.DiagramCutAssembly
import MapFolding.RayFaceAccounting
import MapFolding.SlabOrder

/-! A partial stack at a ray abscissa. Gaps that continue through the
abscissa contain the two blocks of gaps whose endpoints are there. The
matching and parity theorems fix one order for those two blocks. -/

namespace MapFolding.RayStationStack

open GluingCandidate StackAssembly RayParity RayFaceAccounting

variable {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
variable {atX : Nat}

/-- The closed interval of a gap reaches the ray abscissa. -/
def Reaches (x : WordPoint word → Nat) (atX : Nat) (g : Fin (word.length + 1)) : Prop :=
  x (gapLeft word g) ≤ atX ∧ atX ≤ x (gapRight word g)

private abbrev Gap := Fin (word.length + 1)

private theorem endpoint_marker
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    {j : Fin word.length} (ray : (word.get j).switchWalls = true)
    (atJ : x (markerPoint j) = atX) {p : WordPoint word} (atP : x p = atX) :
    ∃ k : Fin word.length, markerPoint k = p ∧ (word.get k).switchWalls = true ∧
      x (markerPoint k) = atX := by
  have rayNotStation := markerPoint_not_station ((switchWalls_eq_isRay j).symm.trans ray)
  have notStation : ¬ IsStation word p := fun st =>
    rayNotStation (stations st (atP.trans atJ.symm) ▸ st)
  obtain ⟨k, kp, kRay⟩ := exists_ray_of_not_station notStation
  exact ⟨k, kp, kRay, kp.symm ▸ atP⟩

/-- At a ray abscissa, all gaps passing through it are above every
ray at that abscissa. Otherwise matching would put a mark in the
interior of one of those gaps. -/
theorem through_higher (order : RayDiagram.WordDrawingOrder x height)
    (injective : Function.Injective height)
    (matched : RayDiagram.matchingRays (RayDiagram.drawWord x height) = true)
    {j : Fin word.length} (ray : (word.get j).switchWalls = true)
    {g : Gap (word := word)} (through : InGap x (markerPoint j) g) :
    height (gapRun word j.castSucc) < height (gapRun word g) := by
  obtain ⟨r, mem, y, left, right⟩ := RayDiagram.drawWord_run_of_gap_of_order order.gaps injective g
  have seg := DiagramSeparator.gap_segment order injective mem y left right
  obtain ⟨c, read⟩ := Option.isSome_iff_exists.mp ((switchWalls_eq_isRay j).symm.trans ray)
  obtain ⟨upper, upperMem, level, mark⟩ := RayDiagram.drawWord_mark_of_order order read
  by_contra! below
  have lower : r.height ≤ upper.height := by rw [y, level]; exact below
  have markHere : (x (markerPoint j), c) ∈ r.marks := by
    rcases lt_or_eq_of_le lower with lt | eq
    · have span := Horizontal.gap_in_run_span_of_gaps order.gaps g
      have reaches : r.covers (x (markerPoint j)) = true := by
        simp [RayDiagram.Run.covers, left, right, span.1.trans through.1.le, through.2.le.trans span.2]
      exact RayDiagram.match_of_matchingRays matched upperMem mem mark lt reaches
    · exact (RayDiagram.drawWord_run_eq_of_height injective mem upperMem eq).symm ▸ mark
  have point : x (markerPoint j) ∈ r.points :=
    List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map_of_mem markHere))
  exact r.no_point_inside_segment ((RayDiagram.drawWord_localGeometry_of_order order).2.1 r mem) seg point through

/-- Rays at one abscissa have one label and one parity. -/
theorem aligned_agree (order : RayDiagram.WordDrawingOrder x height)
    (injective : Function.Injective height)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : RayDiagram.check (RayDiagram.drawWord x height) = true)
    {j k : Fin word.length} (rayJ : (word.get j).switchWalls = true)
    (rayK : (word.get k).switchWalls = true) (aligned : x (markerPoint j) = x (markerPoint k)) :
    word.get j = word.get k ∧ j.val % 2 = k.val % 2 := by
  have matched := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp checked).1).2
  have parity := RayFaceAccounting.alignedRaysSameSide order injective stations checked
  rcases lt_trichotomy (height (gapRun word j.castSucc)) (height (gapRun word k.castSucc)) with before | eq | after
  · exact ⟨(RayDiagram.aligned_labels_of_matchingRays order matched rayK rayJ before aligned.symm).symm,
      (parity k j rayK rayJ before aligned.symm).symm⟩
  · have same := ray_eq_of_same_height_and_x order.gaps injective rayJ rayK eq aligned
    simp [same]
  · exact ⟨RayDiagram.aligned_labels_of_matchingRays order matched rayJ rayK after aligned,
      parity j k rayJ rayK after aligned⟩

/-- Whether the left gap lies lower in the layer stack at this ray. -/
def leftBelow (first : Bool) (word : List Junction) (j : Fin word.length) : Bool :=
  first ^^ (decide (j.val % 2 = 0) ^^ (word.get j == .south))

/-- The physical left-to-right block order realizes the specified ray step. -/
theorem step_of_ray_order (first : Bool) {j : Fin word.length}
    (ray : (word.get j).switchWalls = true) (interval : Gap (word := word) → Nat × Nat)
    (before : if leftBelow first word j then
      BelowTunnel (interval (leftTunnelColumn word j)) (interval (rightTunnelColumn word j))
      else BelowTunnel (interval (rightTunnelColumn word j)) (interval (leftTunnelColumn word j))) :
    TunnelStep (word.get j) (tunnelPhase first word.get j.castSucc) (interval j.castSucc) (interval j.succ) := by
  rw [tunnelPhase_eq_ray_direction]
  simp only [Fin.val_castSucc]
  unfold leftBelow leftTunnelColumn rightTunnelColumn at before
  change (if first ^^ (decide (j.val % 2 = 0) ^^ (word.get j == .south)) then
      BelowTunnel (interval _) (interval _) else BelowTunnel (interval _) (interval _)) at before
  generalize read : word.get j = letter at ray before ⊢
  generalize decide (j.val % 2 = 0) = even at before ⊢
  generalize goingRight word j.val = travel at before ⊢
  cases letter <;> cases first <;> cases even <;> cases travel <;>
    simp [Junction.switchWalls, TunnelStep] at ray before ⊢ <;> assumption


/-- Wall coordinates for the gaps incident to one ray abscissa. Through
tunnels remain nested around the affected gaps, and their walls are
outside the local links. -/
structure LocalOrder (first : Bool) (x : WordPoint word → Nat) (height : RunIndex word → Nat)
    (atX : Nat) where
  coord : Wall word.length → Nat
  distinct : ∀ {p q}, Reaches x atX p.2 → Reaches x atX q.2 → coord p = coord q → p = q
  ordered : ∀ g, Reaches x atX g → coord (false, g) < coord (true, g)
  laminar : ∀ {g k}, Reaches x atX g → Reaches x atX k → g ≠ k →
    LaminarTunnels (coordinateInterval coord g) (coordinateInterval coord k)
  contains : ∀ {g k}, Reaches x atX g → Reaches x atX k → GapOverlap x g k →
    height (gapRun word g) < height (gapRun word k) →
    InsideTunnel (coordinateInterval coord g) (coordinateInterval coord k)
  step : ∀ j, x (markerPoint j) = atX →
    TunnelStep (word.get j) (tunnelPhase first word.get j.castSucc)
      (coordinateInterval coord j.castSucc) (coordinateInterval coord j.succ)
  links : ∀ j k, j ≠ k → x (markerPoint j) = atX → x (markerPoint k) = atX →
    ∀ a b, ¬ linkCrosses coord (link word.get j a) (link word.get k b)

private theorem through_or_ends {g : Gap (word := word)} (active : Reaches x atX g) :
    (x (gapLeft word g) < atX ∧ atX < x (gapRight word g)) ∨
      x (gapRight word g) = atX ∨ x (gapLeft word g) = atX := by
  have ⟨lo, hi⟩ := active
  omega

private theorem ending_gap_ray
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    {j : Fin word.length} (rayJ : (word.get j).switchWalls = true) (atJ : x (markerPoint j) = atX)
    {g : Gap (word := word)} (ending : x (gapLeft word g) = atX ∨ x (gapRight word g) = atX) :
    ∃ k : Fin word.length, (word.get k).switchWalls = true ∧ x (markerPoint k) = atX ∧
      gapRun word g = gapRun word k.castSucc := by
  have one : ∀ p : WordPoint word, x p = atX → (p = g.castSucc ∨ p = g.succ) →
      ∃ k : Fin word.length, (word.get k).switchWalls = true ∧ x (markerPoint k) = atX ∧
        gapRun word g = gapRun word k.castSucc := by
    intro p atP ends
    obtain ⟨k, kp, ray, atK⟩ := endpoint_marker stations rayJ atJ atP
    refine ⟨k, ray, atK, ?_⟩
    rcases ends with rfl | rfl
    · have same : g = k.succ := Fin.ext (congrArg (fun p : WordPoint word => p.val) kp.symm)
      rw [same, ray_same_run k ray]
    · have same : g = k.castSucc := Fin.ext
        (Nat.succ.inj (congrArg (fun p : WordPoint word => p.val) kp.symm))
      rw [same]
  rcases ending with l | r
  · apply one (gapLeft word g) l
    cases dir : goingRight word g.val <;> simp [gapLeft, dir]
  · apply one (gapRight word g) r
    cases dir : goingRight word g.val <;> simp [gapRight, dir]

/-- At an abscissa with both rays and through gaps, the highest ray
sees the lowest through gap. -/
theorem exists_visible_at_ray_of_through
    (order : RayDiagram.WordDrawingOrder x height) (injective : Function.Injective height)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (matched : RayDiagram.matchingRays (RayDiagram.drawWord x height) = true)
    {j : Fin word.length} (ray : (word.get j).switchWalls = true)
    (hasThrough : ∃ g, InGap x (markerPoint j) g) :
    ∃ k g, x (markerPoint k) = x (markerPoint j) ∧ VisibleToGap x height k g ∧
      (∀ m, (word.get m).switchWalls = true → x (markerPoint m) = x (markerPoint j) →
        height (gapRun word m.castSucc) ≤ height (gapRun word k.castSucc)) ∧
      (∀ p, InGap x (markerPoint j) p → height (gapRun word g) ≤ height (gapRun word p)) := by
  classical
  let rays := Finset.univ.filter fun k : Fin word.length =>
    (word.get k).switchWalls = true ∧ x (markerPoint k) = x (markerPoint j)
  let through := Finset.univ.filter fun g => InGap x (markerPoint j) g
  have hasRay : rays.Nonempty := ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ray, rfl⟩⟩
  obtain ⟨p, atP⟩ := hasThrough
  have hasGap : through.Nonempty := ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, atP⟩⟩
  obtain ⟨k, hk, top⟩ := Finset.exists_max_image rays (fun k => height (gapRun word k.castSucc)) hasRay
  obtain ⟨g, hg, bottom⟩ := Finset.exists_min_image through (fun g => height (gapRun word g)) hasGap
  obtain ⟨atK, same⟩ := (Finset.mem_filter.mp hk).2
  have inside : InGap x (markerPoint k) g := by
    unfold InGap
    rw [same]
    exact (Finset.mem_filter.mp hg).2
  refine ⟨k, g, same, ⟨atK, inside, through_higher order injective matched atK inside, ?_⟩,
    fun m r atM => top m (Finset.mem_filter.mpr ⟨Finset.mem_univ _, r, atM⟩),
    fun q pass => bottom q (Finset.mem_filter.mpr ⟨Finset.mem_univ _, pass⟩)⟩
  rintro ⟨q, above, below, lo, hi⟩
  rw [same] at lo hi
  obtain ⟨i, run, l, r⟩ := covered_run_has_ordered_gap order.gaps q ⟨lo, hi⟩
  rcases through_or_ends (show Reaches x (x (markerPoint j)) i from ⟨l, r⟩) with pass | ending
  · have le := bottom i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, pass⟩)
    rw [run] at le
    exact below.not_ge le
  · obtain ⟨m, rayM, atM, runM⟩ := ending_gap_ray stations ray rfl ending.symm
    have le := top m (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rayM, atM⟩)
    rw [← runM, run] at le
    exact above.not_ge le

private theorem through_higher_than_end
    (order : RayDiagram.WordDrawingOrder x height) (injective : Function.Injective height)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (matched : RayDiagram.matchingRays (RayDiagram.drawWord x height) = true)
    {j : Fin word.length} (rayJ : (word.get j).switchWalls = true) (atJ : x (markerPoint j) = atX)
    {g k : Gap (word := word)} (through : x (gapLeft word k) < atX ∧ atX < x (gapRight word k))
    (ending : x (gapLeft word g) = atX ∨ x (gapRight word g) = atX) :
    height (gapRun word g) < height (gapRun word k) := by
  obtain ⟨m, ray, atM, same⟩ := ending_gap_ray stations rayJ atJ ending
  rw [same]
  apply through_higher order injective matched ray
  unfold InGap
  rwa [atM]

private theorem at_ray (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    {j k : Fin word.length} (ray : (word.get j).switchWalls = true)
    (atJ : x (markerPoint j) = atX) (atK : x (markerPoint k) = atX) :
    (word.get k).switchWalls = true := by
  obtain ⟨m, point, rayM, _⟩ := endpoint_marker stations ray atJ atK
  exact markerPoint_injective point ▸ rayM

private def through (x : WordPoint word → Nat) (atX : Nat) (g : Gap (word := word)) : Prop :=
  x (gapLeft word g) < atX ∧ atX < x (gapRight word g)

private instance (g : Gap (word := word)) : Decidable (through x atX g) := by
  unfold through
  infer_instance

private def lowerBlock (x : WordPoint word → Nat) (atX : Nat) (shift : Bool) (g : Gap (word := word)) :
    Prop := (decide (x (gapRight word g) = atX)) = shift

private instance (g : Gap (word := word)) (shift : Bool) : Decidable (lowerBlock x atX shift g) := by
  unfold lowerBlock
  infer_instance

private def localInterval (x : WordPoint word → Nat) (y : Gap (word := word) → Nat) (atX : Nat)
    (shift : Bool) (H : Nat) (g : Gap (word := word)) : Nat × Nat :=
  if through x atX g then (H - 1 - y g, 5 * H + y g)
  else if lowerBlock x atX shift g then (2 * H - 1 - y g, 2 * H + y g)
  else (4 * H - 1 - y g, 4 * H + y g)

private def wall (interval : Gap (word := word) → Nat × Nat) (p : Wall word.length) : Nat :=
  if p.1 then (interval p.2).2 else (interval p.2).1

private theorem interval_wall (interval : Gap (word := word) → Nat × Nat) (g : Gap (word := word)) :
    coordinateInterval (wall interval) g = interval g := Prod.eta _


private theorem terminal_ends (order : RayDiagram.WordDrawingOrder x height) {g : Gap (word := word)}
    (active : Reaches x atX g) (terminal : ¬ through x atX g) :
    (x (gapRight word g) = atX ∧ x (gapLeft word g) < atX) ∨
      (x (gapLeft word g) = atX ∧ atX < x (gapRight word g)) := by
  have width := order.gaps g
  rcases through_or_ends active with across | right | left
  · exact (terminal across).elim
  · exact Or.inl ⟨right, right ▸ width⟩
  · exact Or.inr ⟨left, left ▸ width⟩

private theorem terminal_overlap_iff (order : RayDiagram.WordDrawingOrder x height) {shift : Bool}
    {g k : Gap (word := word)} (ag : Reaches x atX g) (ak : Reaches x atX k)
    (tg : ¬ through x atX g) (tk : ¬ through x atX k) :
    GapOverlap x g k ↔ (lowerBlock x atX shift g ↔ lowerBlock x atX shift k) := by
  rcases terminal_ends order ag tg with eg | eg <;>
    rcases terminal_ends order ak tk with ek | ek <;> cases shift <;>
    simp [GapOverlap, lowerBlock, eg.1, ek.1, eg.2, ek.2, ne_of_gt eg.2, ne_of_gt ek.2]

private theorem localInterval_ordered {y : Gap (word := word) → Nat} {g : Gap (word := word)}
    {shift : Bool} {H : Nat} (bound : y g < H) :
    (localInterval x y atX shift H g).1 < (localInterval x y atX shift H g).2 := by
  by_cases pass : through x atX g
  · simp only [localInterval, pass, ite_true]
    omega
  · simp only [localInterval, pass, ite_false]
    split <;> dsimp only <;> omega

private theorem inside_through {y : Gap (word := word) → Nat} {g k : Gap (word := word)}
    {shift : Bool} {H : Nat} (boundG : y g < H) (boundK : y k < H)
    (ends : ¬ through x atX g) (pass : through x atX k) :
    InsideTunnel (localInterval x y atX shift H g) (localInterval x y atX shift H k) := by
  simp only [localInterval, ends, pass, ite_false, ite_true]
  split <;> unfold InsideTunnel <;> dsimp <;> omega

private theorem inside_same_block {y : Gap (word := word) → Nat} {g k : Gap (word := word)}
    {shift : Bool} {H : Nat} (boundG : y g < H) (boundK : y k < H)
    (sameThrough : through x atX g ↔ through x atX k)
    (sameSide : ¬ through x atX g → (lowerBlock x atX shift g ↔ lowerBlock x atX shift k))
    (lower : y g < y k) :
    InsideTunnel (localInterval x y atX shift H g) (localInterval x y atX shift H k) := by
  by_cases pass : through x atX g
  · have passK := sameThrough.mp pass
    simp only [localInterval, pass, passK, ite_true, InsideTunnel]
    omega
  · have endK := mt sameThrough.mpr pass
    by_cases lo : lowerBlock x atX shift g
    · have loK := (sameSide pass).mp lo
      simp only [localInterval, pass, endK, lo, loK, ite_true, ite_false, InsideTunnel]
      omega
    · have hiK := mt (sameSide pass).mpr lo
      simp only [localInterval, pass, endK, lo, hiK, ite_false, InsideTunnel]
      omega

private theorem below_between_blocks {y : Gap (word := word) → Nat} {g k : Gap (word := word)}
    {shift : Bool} {H : Nat} (boundG : y g < H) (boundK : y k < H)
    (endsG : ¬ through x atX g) (endsK : ¬ through x atX k)
    (lower : lowerBlock x atX shift g) (higher : ¬ lowerBlock x atX shift k) :
    BelowTunnel (localInterval x y atX shift H g) (localInterval x y atX shift H k) := by
  simp only [localInterval, endsG, endsK, lower, higher, ite_true, ite_false, BelowTunnel]
  omega

private theorem left_column_terminal {k : Fin word.length}
    (ray : (word.get k).switchWalls = true) (atK : x (markerPoint k) = atX) :
    x (gapRight word (leftTunnelColumn word k)) = atX ∧ ¬ through x atX (leftTunnelColumn word k) := by
  have eq : x (gapRight word (leftTunnelColumn word k)) = atX := by rwa [(adjacent_ray_gaps k ray).1]
  exact ⟨eq, fun pass => (show atX < x (gapRight word (leftTunnelColumn word k)) from pass.2).ne eq.symm⟩

private theorem right_column_terminal {k : Fin word.length} (ray : (word.get k).switchWalls = true)
    (atK : x (markerPoint k) = atX) :
    x (gapLeft word (rightTunnelColumn word k)) = atX ∧ ¬ through x atX (rightTunnelColumn word k) := by
  have eq : x (gapLeft word (rightTunnelColumn word k)) = atX := by rwa [(adjacent_ray_gaps k ray).2]
  exact ⟨eq, fun pass => (show x (gapLeft word (rightTunnelColumn word k)) < atX from pass.1).ne eq⟩

private theorem below_ray_columns (order : RayDiagram.WordDrawingOrder x height)
    {y : Gap (word := word) → Nat} {H : Nat} (bound : ∀ g, y g < H)
    {k : Fin word.length} (ray : (word.get k).switchWalls = true) (atK : x (markerPoint k) = atX)
    (shift : Bool) :
    let interval := localInterval x y atX shift H
    if shift then BelowTunnel (interval (leftTunnelColumn word k)) (interval (rightTunnelColumn word k))
    else BelowTunnel (interval (rightTunnelColumn word k)) (interval (leftTunnelColumn word k)) := by
  have ⟨left, leftEnd⟩ := left_column_terminal ray atK
  have ⟨right, rightEnd⟩ := right_column_terminal ray atK
  have rBefore : atX < x (gapRight word (rightTunnelColumn word k)) :=
    right ▸ order.gaps (rightTunnelColumn word k)
  cases shift
  · exact below_between_blocks (bound _) (bound _) rightEnd leftEnd
      (by simp [lowerBlock, ne_of_gt rBefore]) (by simp [lowerBlock, left])
  · exact below_between_blocks (bound _) (bound _) leftEnd rightEnd
      (by simp [lowerBlock, left]) (by simp [lowerBlock, ne_of_gt rBefore])


private theorem local_contains (order : RayDiagram.WordDrawingOrder x height)
    (injective : Function.Injective height)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (matched : RayDiagram.matchingRays (RayDiagram.drawWord x height) = true)
    {j : Fin word.length} (ray : (word.get j).switchWalls = true)
    (atJ : x (markerPoint j) = atX) {H : Nat}
    (bound : ∀ g : Gap (word := word), height (gapRun word g) < H)
    {shift : Bool} {g k : Gap (word := word)}
    (ag : Reaches x atX g) (ak : Reaches x atX k) (overlap : GapOverlap x g k)
    (higher : height (gapRun word g) < height (gapRun word k)) :
    InsideTunnel (localInterval x (fun i => height (gapRun word i)) atX shift H g)
      (localInterval x (fun i => height (gapRun word i)) atX shift H k) := by
  by_cases passG : through x atX g
  · by_cases passK : through x atX k
    · exact inside_same_block (bound g) (bound k) (iff_of_true passG passK)
        (fun falseG => (falseG passG).elim) higher
    · have endings := (through_or_ends ak).resolve_left passK
      have lower := through_higher_than_end order injective stations matched ray atJ passG endings.symm
      exact (higher.not_gt lower).elim
  · by_cases passK : through x atX k
    · exact inside_through (bound g) (bound k) passG passK
    · exact inside_same_block (bound g) (bound k) (iff_of_false passG passK)
        (fun _ => (terminal_overlap_iff order ag ak passG passK).mp overlap) higher

private theorem local_laminar (order : RayDiagram.WordDrawingOrder x height)
    (injective : Function.Injective height)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (matched : RayDiagram.matchingRays (RayDiagram.drawWord x height) = true)
    {j : Fin word.length} (ray : (word.get j).switchWalls = true)
    (atJ : x (markerPoint j) = atX) {H : Nat}
    (bound : ∀ g : Gap (word := word), height (gapRun word g) < H)
    {shift : Bool} {g k : Gap (word := word)}
    (ag : Reaches x atX g) (ak : Reaches x atX k) (different : g ≠ k) :
    LaminarTunnels (localInterval x (fun i => height (gapRun word i)) atX shift H g)
      (localInterval x (fun i => height (gapRun word i)) atX shift H k) := by
  by_cases overlap : GapOverlap x g k
  · have differentY := fun eq => DiagramCut.gap_run_ne_of_overlap order.gaps different overlap (injective eq)
    rcases lt_or_gt_of_ne differentY with before | after
    · exact Or.inr (Or.inr (Or.inl
        (local_contains order injective stations matched ray atJ bound ag ak overlap before)))
    · exact Or.inr (Or.inr (Or.inr
        (local_contains order injective stations matched ray atJ bound ak ag overlap.symm after)))
  have noThrough {i l : Gap (word := word)} (h : ¬ GapOverlap x i l) (active : Reaches x atX l) :
      ¬ through x atX i := by
    intro pass
    exact h ⟨pass.1.trans_le active.2, active.1.trans_lt pass.2⟩
  have endG := noThrough overlap ak
  have endK := noThrough (fun h => overlap h.symm) ag
  have apart := mt (terminal_overlap_iff order (shift := shift) ag ak endG endK).mpr overlap
  by_cases lo : lowerBlock x atX shift g
  · have hi : ¬ lowerBlock x atX shift k := fun h => apart (iff_of_true lo h)
    exact Or.inl (below_between_blocks (bound g) (bound k) endG endK lo hi)
  · have hi : lowerBlock x atX shift k := by
      by_contra absent
      exact apart (iff_of_false lo absent)
    exact Or.inr (Or.inl (below_between_blocks (bound k) (bound g) endK endG hi lo))

private def selectWall (a : Nat × Nat) (p : Bool) : Nat := if p then a.2 else a.1

private theorem nested_links_noncrossing {l r L R : Nat × Nat}
    (ll : InsideTunnel l L) (rr : InsideTunnel r R)
    (orderedL : l.1 < l.2) (orderedR : r.1 < r.2)
    (apart : BelowTunnel L R ∨ BelowTunnel R L) (a b : Bool) :
    ¬ Alternates (selectWall l a) (selectWall r (!a)) (selectWall L b) (selectWall R (!b)) := by
  rcases apart with before | after <;> cases a <;> cases b <;>
    simp only [InsideTunnel, BelowTunnel, selectWall, Bool.false_eq_true, Bool.not_false, Bool.not_true,
      ↓reduceIte, Alternates, Nat.min_def, Nat.max_def] at * <;>
    split_ifs <;> omega

private theorem links_at_rays {coord : Wall word.length → Nat} {j k : Fin word.length}
    (rayJ : (word.get j).switchWalls = true) (rayK : (word.get k).switchWalls = true) (a b : Bool) :
    let ap := if goingRight word j.val then a else !a
    let bp := if goingRight word k.val then b else !b
    linkCrosses coord (link word.get j a) (link word.get k b) ↔
      Alternates (coord (ap, leftTunnelColumn word j)) (coord (!ap, rightTunnelColumn word j))
        (coord (bp, leftTunnelColumn word k)) (coord (!bp, rightTunnelColumn word k)) := by
  change word[j.val].switchWalls = true at rayJ
  change word[k.val].switchWalls = true at rayK
  cases aj : goingRight word j.val <;> cases bk : goingRight word k.val <;>
    simp only [linkCrosses, link, leftTunnelColumn, rightTunnelColumn, List.get_eq_getElem, aj, bk,
      rayJ, rayK, Bool.false_eq_true, ↓reduceIte, Bool.xor_true, Bool.not_not, Alternates, min_comm, max_comm]


private theorem active_ray_columns (order : RayDiagram.WordDrawingOrder x height)
    {k : Fin word.length} (ray : (word.get k).switchWalls = true) (atK : x (markerPoint k) = atX) :
    Reaches x atX (leftTunnelColumn word k) ∧ Reaches x atX (rightTunnelColumn word k) := by
  have left := (left_column_terminal ray atK).1
  have right := (right_column_terminal ray atK).1
  exact ⟨⟨left ▸ (order.gaps (leftTunnelColumn word k)).le, left.ge⟩,
    ⟨right.le, right ▸ (order.gaps (rightTunnelColumn word k)).le⟩⟩

private theorem nested_ray_columns (order : RayDiagram.WordDrawingOrder x height)
    (injective : Function.Injective height)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (matched : RayDiagram.matchingRays (RayDiagram.drawWord x height) = true)
    {H : Nat} (bound : ∀ g : Gap (word := word), height (gapRun word g) < H) (shift : Bool)
    {p q : Fin word.length} (rayP : (word.get p).switchWalls = true) (rayQ : (word.get q).switchWalls = true)
    (atP : x (markerPoint p) = atX) (atQ : x (markerPoint q) = atX)
    (lower : height (gapRun word p.castSucc) < height (gapRun word q.castSucc)) :
    let interval := localInterval x (fun i => height (gapRun word i)) atX shift H
    InsideTunnel (interval (leftTunnelColumn word p)) (interval (leftTunnelColumn word q)) ∧
    InsideTunnel (interval (rightTunnelColumn word p)) (interval (rightTunnelColumn word q)) := by
  have pLeft := (left_column_terminal rayP atP).1
  have pRight := (right_column_terminal rayP atP).1
  have qLeft := (left_column_terminal rayQ atQ).1
  have qRight := (right_column_terminal rayQ atQ).1
  have leftOL : GapOverlap x (leftTunnelColumn word p) (leftTunnelColumn word q) := by
    unfold GapOverlap
    rw [pLeft, qLeft]
    exact ⟨pLeft ▸ order.gaps _, qLeft ▸ order.gaps _⟩
  have rightOL : GapOverlap x (rightTunnelColumn word p) (rightTunnelColumn word q) := by
    unfold GapOverlap
    rw [pRight, qRight]
    exact ⟨qRight ▸ order.gaps _, pRight ▸ order.gaps _⟩
  obtain ⟨pL, pR⟩ := active_ray_columns order rayP atP
  obtain ⟨qL, qR⟩ := active_ray_columns order rayQ atQ
  obtain ⟨pYL, pYR⟩ := adjacent_ray_runs p rayP
  obtain ⟨qYL, qYR⟩ := adjacent_ray_runs q rayQ
  exact ⟨local_contains order injective stations matched rayP atP bound pL qL leftOL
      (by rwa [pYL, qYL]),
    local_contains order injective stations matched rayP atP bound pR qR rightOL
      (by rwa [pYR, qYR])⟩

/-- A checked diagram admits a partial wall order at every ray abscissa.
Both one-sided height orders, the local crease directions, and every
same-abscissa crease link hold in this order. -/
theorem exists_localOrder_at_ray (first : Bool) (order : RayDiagram.WordDrawingOrder x height)
    (injective : Function.Injective height)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : RayDiagram.check (RayDiagram.drawWord x height) = true)
    {j : Fin word.length} (rayJ : (word.get j).switchWalls = true) (atJ : x (markerPoint j) = atX) :
    ∃ localOrder : LocalOrder first x height atX,
      ∀ {g k}, x (gapLeft word k) < atX → atX < x (gapRight word k) →
        (x (gapLeft word g) = atX ∨ x (gapRight word g) = atX) →
        InsideTunnel (coordinateInterval localOrder.coord g) (coordinateInterval localOrder.coord k) := by
  let y := fun g : Gap (word := word) => height (gapRun word g)
  let H := (Finset.univ : Finset (Gap (word := word))).sup y + 1
  have bound (g : Gap (word := word)) : y g < H :=
    Nat.lt_succ_of_le (Finset.le_sup (f := y) (Finset.mem_univ g))
  let shift := leftBelow first word j
  let interval := localInterval x y atX shift H
  have matched := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp checked).1).2
  have ordered (g : Gap (word := word)) : (interval g).1 < (interval g).2 :=
    localInterval_ordered (bound g)
  have laminar {g k : Gap (word := word)} (hg : Reaches x atX g) (hk : Reaches x atX k)
      (different : g ≠ k) : LaminarTunnels (interval g) (interval k) :=
    local_laminar order injective stations matched rayJ atJ bound hg hk different
  have blockOrder {k : Fin word.length} (ray : (word.get k).switchWalls = true)
      (atK : x (markerPoint k) = atX) :
      if shift then
        BelowTunnel (interval (leftTunnelColumn word k)) (interval (rightTunnelColumn word k))
      else BelowTunnel (interval (rightTunnelColumn word k)) (interval (leftTunnelColumn word k)) :=
    below_ray_columns order bound ray atK shift
  refine ⟨⟨wall interval, ?_, fun g _ => ordered g, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rintro ⟨a, g⟩ ⟨b, k⟩ hg hk eq
    by_cases same : g = k
    · subst k
      have orderG := ordered g
      cases a <;> cases b <;> simp [wall] at eq ⊢ <;> omega
    · exact ((laminar hg hk same).wall_ne (ordered g) (ordered k) a b eq).elim
  · intro g k hg hk neq
    simpa only [interval_wall] using laminar hg hk neq
  · intro g k hg hk overlap hy
    rw [interval_wall, interval_wall]
    exact local_contains order injective stations matched rayJ atJ bound hg hk overlap hy
  · intro k atK
    have rayK := at_ray stations rayJ atJ atK
    obtain ⟨letter, parity⟩ := aligned_agree order injective stations checked rayJ rayK (atJ.trans atK.symm)
    have common : leftBelow first word k = shift := by
      unfold shift leftBelow
      rw [← letter, ← parity]
    simp only [interval_wall]
    apply step_of_ray_order first rayK
    rw [common]
    exact blockOrder rayK atK
  · intro p q neq atP atQ a b
    have rayP := at_ray stations rayJ atJ atP
    have rayQ := at_ray stations rayJ atJ atQ
    have form := links_at_rays (coord := wall interval) rayP rayQ a b
    dsimp only at form
    rw [form]
    let ap := if goingRight word p.val then a else !a
    let bp := if goingRight word q.val then b else !b
    let l := interval (leftTunnelColumn word p)
    let r := interval (rightTunnelColumn word p)
    let L := interval (leftTunnelColumn word q)
    let R := interval (rightTunnelColumn word q)
    change ¬ Alternates (selectWall l ap) (selectWall r (!ap)) (selectWall L bp) (selectWall R (!bp))
    have differentY : y p.castSucc ≠ y q.castSucc := fun h =>
      neq (ray_eq_of_same_height_and_x order.gaps injective rayP rayQ h (atP.trans atQ.symm))
    have apartP : BelowTunnel l r ∨ BelowTunnel r l := by
      have h := blockOrder rayP atP
      cases hs : shift
      · exact Or.inr (by simpa only [hs, Bool.false_eq_true, ↓reduceIte] using h)
      · exact Or.inl (by simpa only [hs, ↓reduceIte] using h)
    have apartQ : BelowTunnel L R ∨ BelowTunnel R L := by
      have h := blockOrder rayQ atQ
      cases hs : shift
      · exact Or.inr (by simpa only [hs, Bool.false_eq_true, ↓reduceIte] using h)
      · exact Or.inl (by simpa only [hs, ↓reduceIte] using h)
    rcases lt_or_gt_of_ne differentY with below | above
    · obtain ⟨ll, rr⟩ := nested_ray_columns order injective stations matched bound shift rayP rayQ atP atQ below
      exact nested_links_noncrossing ll rr (ordered _) (ordered _) apartQ ap bp
    · obtain ⟨ll, rr⟩ := nested_ray_columns order injective stations matched bound shift rayQ rayP atQ atP above
      have no := nested_links_noncrossing ll rr (ordered _) (ordered _) apartP bp ap
      intro crossing
      exact no (by simpa only [Alternates, or_comm] using crossing)
  · intro g k kl kr ending
    rw [interval_wall, interval_wall]
    apply inside_through (bound g) (bound k) _ ⟨kl, kr⟩
    intro h
    exact ending.elim h.1.ne h.2.ne.symm


/-- With no ray at this abscissa, every point there is a station. -/
theorem station_of_no_ray_at (noRay : ∀ j : Fin word.length, x (markerPoint j) = atX →
    (word.get j).switchWalls = false) {p : WordPoint word} (atP : x p = atX) :
    IsStation word p := by
  by_contra nonstation
  obtain ⟨j, jp, ray⟩ := exists_ray_of_not_station nonstation
  have turn := noRay j (jp.symm ▸ atP)
  rw [turn] at ray
  contradiction

private theorem height_ne_of_no_ray (order : RayDiagram.WordDrawingOrder x height)
    (injective : Function.Injective height)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (noRay : ∀ j : Fin word.length, x (markerPoint j) = atX → (word.get j).switchWalls = false)
    {g k : Gap (word := word)} (ag : Reaches x atX g) (ak : Reaches x atX k) (ne : g ≠ k) :
    height (gapRun word g) ≠ height (gapRun word k) := by
  have impossible {a b : Gap (word := word)} (earlier : a.val < b.val)
      (aa : Reaches x atX a) (bb : Reaches x atX b) (same : gapRun word a = gapRun word b) : False := by
    have weak := Horizontal.weak_order_on_run_of_gaps order.gaps (first := a) (last := b)
      (congrArg Fin.val same) (s := a.succ) (u := b.castSucc)
      (Nat.le_succ _) (Nat.le_succ _) (Nat.succ_le_of_lt earlier)
    have dirEq : goingRight word a.val = goingRight word b.val :=
      congrArg (fun r : RunIndex word => r.val % 2 == 0) same
    obtain ⟨ap, bp⟩ : x a.succ = atX ∧ x b.castSucc = atX := by
      unfold Reaches at aa bb
      cases dir : goingRight word b.val <;>
        simp only [gapLeft, gapRight, dirEq, dir, Bool.false_eq_true, ↓reduceIte] at aa bb weak <;> omega
    have adjacent := stations (station_of_no_ray_at noRay ap) (ap.trans bp.symm)
    have index : a.val + 1 = b.val := congrArg (fun p : WordPoint word => p.val) adjacent
    let j : Fin word.length := ⟨a.val, by have := b.isLt; omega⟩
    have atJ : x (markerPoint j) = atX := ap
    have turn : (toRay word[j.val]).isSome = false := (switchWalls_eq_isRay j).symm.trans (noRay j atJ)
    have step := runNumber_step (word := word) j.isLt
    simp only [turn, Bool.false_eq_true, ↓reduceIte] at step
    change runNumber word (a.val + 1) = runNumber word a.val + 1 at step
    have equal : runNumber word a.val = runNumber word b.val := congrArg Fin.val same
    rw [index, ← equal] at step
    omega
  intro eq
  rcases lt_or_gt_of_ne (fun same : g.val = k.val => ne (Fin.ext same)) with before | after
  · exact impossible before ag ak (injective eq)
  · exact impossible after ak ag (injective eq.symm)

private def heightInterval (H h : Nat) : Nat × Nat := (H - 1 - h, H + h)

private theorem heightInterval_inside {H a b : Nat} (hb : b < H) (lt : a < b) :
    InsideTunnel (heightInterval H a) (heightInterval H b) := by
  simp only [heightInterval, InsideTunnel]
  omega

private theorem left_right_reaches (order : RayDiagram.WordDrawingOrder x height)
    {j : Fin word.length} (atJ : x (markerPoint j) = atX) :
    Reaches x atX j.castSucc ∧ Reaches x atX j.succ := by
  have contains (g : Gap (word := word)) (endp : markerPoint j = g.castSucc ∨ markerPoint j = g.succ) :
      Reaches x atX g := by
    have width := order.gaps g
    unfold Reaches
    rw [← atJ]
    rcases endp with e | e <;> rw [e] <;>
      cases d : goingRight word g.val <;> simp only [gapLeft, gapRight, d, Bool.false_eq_true,
        ↓reduceIte] at width ⊢ <;> omega
  exact ⟨contains _ (Or.inr rfl), contains _ (Or.inl rfl)⟩

private theorem exists_localOrder_without_ray (first : Bool) (order : RayDiagram.WordDrawingOrder x height)
    (injective : Function.Injective height)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (noRay : ∀ j : Fin word.length, x (markerPoint j) = atX → (word.get j).switchWalls = false) :
    Nonempty (LocalOrder first x height atX) := by
  let y := fun g : Gap (word := word) => height (gapRun word g)
  let H := (Finset.univ : Finset (Gap (word := word))).sup y + 1
  have bound (g : Gap (word := word)) : y g < H :=
    Nat.lt_succ_of_le (Finset.le_sup (f := y) (Finset.mem_univ g))
  let interval := fun g => heightInterval H (y g)
  have ordered (g : Gap (word := word)) : (interval g).1 < (interval g).2 := by
    have := bound g
    dsimp only [interval, heightInterval]
    omega
  have inside {g k : Gap (word := word)} (lt : y g < y k) :
      InsideTunnel (interval g) (interval k) :=
    heightInterval_inside (bound k) lt
  have laminar {g k : Gap (word := word)} (hg : Reaches x atX g) (hk : Reaches x atX k)
      (ne : g ≠ k) : LaminarTunnels (interval g) (interval k) := by
    rcases lt_or_gt_of_ne (height_ne_of_no_ray order injective stations noRay hg hk ne) with lower | upper
    · exact Or.inr (Or.inr (Or.inl (inside lower)))
    · exact Or.inr (Or.inr (Or.inr (inside upper)))
  refine ⟨⟨wall interval, ?_, fun g _ => ordered g, ?_, ?_, ?_, ?_⟩⟩
  · rintro ⟨a, g⟩ ⟨b, k⟩ hg hk eq
    by_cases same : g = k
    · subst k
      have orderG := ordered g
      cases a <;> cases b <;> simp [wall] at eq ⊢ <;> omega
    · exact ((laminar hg hk same).wall_ne (ordered g) (ordered k) a b eq).elim
  · intro g k hg hk ne
    simpa only [interval_wall] using laminar hg hk ne
  · intro g k _ _ _ lt
    rw [interval_wall, interval_wall]
    exact inside lt
  · intro j atJ
    have turn := noRay j atJ
    simp only [interval_wall]
    cases letter : word.get j
    · rw [letter] at turn
      cases turn
    · rw [letter] at turn
      cases turn
    · simpa only [letter, TunnelStep] using inside (order.east j letter)
    · simpa only [letter, TunnelStep] using inside (order.west j letter)
  · intro j k different atJ atK a b
    have same := stations (station_of_no_ray_at noRay atJ) (atJ.trans atK.symm)
    exact (different (markerPoint_injective same)).elim

/-- Every vertical cut of a checked diagram has a partial wall order for
all gaps incident to that cut. The order realizes all junctions at the
cut, preserves height nesting on both sides, and has no crossing links
among those junctions. -/
theorem exists_localOrder (first : Bool) (order : RayDiagram.WordDrawingOrder x height)
    (injective : Function.Injective height)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : RayDiagram.check (RayDiagram.drawWord x height) = true) :
    Nonempty (LocalOrder first x height atX) := by
  by_cases someRay : ∃ j : Fin word.length, x (markerPoint j) = atX ∧ (word.get j).switchWalls = true
  · obtain ⟨j, atJ, ray⟩ := someRay
    obtain ⟨localOrder, _⟩ := exists_localOrder_at_ray first order injective stations checked ray atJ
    exact ⟨localOrder⟩
  · exact exists_localOrder_without_ray first order injective stations fun j atJ =>
      Bool.eq_false_iff.mpr (fun ray => someRay ⟨j, atJ, ray⟩)


private theorem compare_of_common_gaps {first : Bool} {a b : Nat}
    (left : LocalOrder first x height a) (right : LocalOrder first x height b)
    (order : RayDiagram.WordDrawingOrder x height) (injective : Function.Injective height)
    {p q : Wall word.length} (pl : Reaches x a p.2) (ql : Reaches x a q.2)
    (pr : Reaches x b p.2) (qr : Reaches x b q.2) (distinctCuts : a ≠ b) :
    left.coord p < left.coord q ↔ right.coord p < right.coord q := by
  obtain ⟨u, g⟩ := p
  obtain ⟨v, k⟩ := q
  have gl := left.ordered g pl
  have kl := left.ordered k ql
  have gr := right.ordered g pr
  have kr := right.ordered k qr
  by_cases eq : g = k
  · subst k
    cases u <;> cases v <;> simp [gl, gr, not_lt_of_ge gl.le, not_lt_of_ge gr.le]
  · have ol : GapOverlap x g k := by
      unfold GapOverlap
      simp only [Reaches] at pl ql pr qr
      obtain ⟨pla, plb⟩ := pl
      obtain ⟨qla, qlb⟩ := ql
      obtain ⟨pra, prb⟩ := pr
      obtain ⟨qra, qrb⟩ := qr
      omega
    have different := fun same => DiagramCut.gap_run_ne_of_overlap order.gaps eq ol (injective same)
    rcases lt_or_gt_of_ne different with lower | higher
    · have l := left.contains pl ql ol lower
      have r := right.contains pr qr ol lower
      simp only [InsideTunnel, coordinateInterval] at l r
      cases u <;> cases v <;> omega
    · have l := left.contains ql pl ol.symm higher
      have r := right.contains qr pr ol.symm higher
      simp only [InsideTunnel, coordinateInterval] at l r
      cases u <;> cases v <;> omega

/-- The wall comparisons at every abscissa extend to a single injective
coordinate assignment. Whenever a gap persists across cuts, both wall
coordinates are preserved, including comparisons with other gaps that
persist across the same cuts. -/
theorem exists_coherent_coordinates (first : Bool) (order : RayDiagram.WordDrawingOrder x height)
    (injective : Function.Injective height)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : RayDiagram.check (RayDiagram.drawWord x height) = true) :
    ∃ localOrder : ∀ t, LocalOrder first x height t,
      ∃ coord : Wall word.length → Nat, Function.Injective coord ∧
        ∀ t {p q}, Reaches x t p.2 → Reaches x t q.2 →
          (coord p < coord q ↔ (localOrder t).coord p < (localOrder t).coord q) := by
  classical
  let localOrder (t : Nat) : LocalOrder first x height t :=
    Classical.choice (exists_localOrder (atX := t) first order injective stations checked)
  let lo (p : Wall word.length) := x (gapLeft word p.2)
  let hi (p : Wall word.length) := x (gapRight word p.2)
  let before (p q : Wall word.length) :=
    ∃ t, lo p ≤ t ∧ t ≤ hi p ∧ lo q ≤ t ∧ t ≤ hi q ∧ (localOrder t).coord p < (localOrder t).coord q
  have agree {a b : Nat} {p q : Wall word.length}
      (pl : Reaches x a p.2) (ql : Reaches x a q.2)
      (pr : Reaches x b p.2) (qr : Reaches x b q.2) :
      (localOrder a).coord p < (localOrder a).coord q ↔ (localOrder b).coord p < (localOrder b).coord q := by
    by_cases eq : a = b
    · subst b
      rfl
    · exact compare_of_common_gaps (localOrder a) (localOrder b) order injective pl ql pr qr eq
  have acyclic : Relation.Acyclic before :=
    SlabOrder.acyclic_of_slab_orders lo hi (fun t p q => (localOrder t).coord p < (localOrder t).coord q)
      (fun p => (order.gaps p.2).le) (fun _ _ => lt_irrefl _) (fun a b => a.trans b)
      (fun pa pb qa qb ra rb sa sb pq => (agree ⟨pa, pb⟩ ⟨qa, qb⟩ ⟨ra, rb⟩ ⟨sa, sb⟩).mp pq)
  obtain ⟨coarse, _, asc⟩ := acyclic.exists_rank Finset.univ (by simp)
  let e := Fintype.equivFin (Wall word.length)
  have finAcyclic :
      Relation.Acyclic (fun i j : Fin (Fintype.card (Wall word.length)) => before (e.symm i) (e.symm j)) :=
    Relation.acyclic_of_rank (fun i j step => asc (e.symm i) (e.symm j) step)
  obtain ⟨fine, distinct, _, cmp⟩ := (exists_injective_rank_iff _).mp finAcyclic
  let coord (p : Wall word.length) := fine (e p)
  have sorted {p q : Wall word.length} (lt : before p q) : coord p < coord q := by
    apply cmp
    simpa using lt
  refine ⟨localOrder, coord, distinct.comp e.injective, ?_⟩
  intro t p q hp hq
  refine ⟨fun lt => ?_, fun lt => sorted ⟨t, hp.1, hp.2, hq.1, hq.2, lt⟩⟩
  rcases lt_trichotomy ((localOrder t).coord p) ((localOrder t).coord q) with h | h | h
  · exact h
  · rw [(localOrder t).distinct hp hq h] at lt
    exact (lt_irrefl _ lt).elim
  · exact ((sorted ⟨t, hq.1, hq.2, hp.1, hp.2, h⟩).not_gt lt).elim


/-- Simultaneously realize whole-column wall order, nesting for every
overlapping pair of gaps, every local folding step, and noncrossing of all
links at a common abscissa. -/
theorem exists_coordinates_for_local_constraints (first : Bool)
    (order : RayDiagram.WordDrawingOrder x height) (injective : Function.Injective height)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : RayDiagram.check (RayDiagram.drawWord x height) = true) :
    ∃ coord : Wall word.length → Nat,
      Function.Injective coord ∧
      (∀ g, coord (false, g) < coord (true, g)) ∧
      (∀ {g k}, GapOverlap x g k → height (gapRun word g) < height (gapRun word k) →
        InsideTunnel (coordinateInterval coord g) (coordinateInterval coord k)) ∧
      (∀ j, TunnelStep (word.get j) (tunnelPhase first word.get j.castSucc)
        (coordinateInterval coord j.castSucc) (coordinateInterval coord j.succ)) ∧
      (∀ j k, j ≠ k → x (markerPoint j) = x (markerPoint k) →
        ∀ a b, ¬ linkCrosses coord (link word.get j a) (link word.get k b)) := by
  obtain ⟨localOrder, coord, inj, compare⟩ := exists_coherent_coordinates first order injective stations checked
  have intervalOrder (t : Nat) {g k : Gap (word := word)} (hg : Reaches x t g) (hk : Reaches x t k) :
      InsideTunnel (coordinateInterval coord g) (coordinateInterval coord k) ↔
        InsideTunnel (coordinateInterval (localOrder t).coord g) (coordinateInterval (localOrder t).coord k) :=
    and_congr (compare t hk hg) (compare t hg hk)
  have disjointOrder (t : Nat) {g k : Gap (word := word)} (hg : Reaches x t g) (hk : Reaches x t k) :
      BelowTunnel (coordinateInterval coord g) (coordinateInterval coord k) ↔
        BelowTunnel (coordinateInterval (localOrder t).coord g) (coordinateInterval (localOrder t).coord k) :=
    compare t hg hk
  refine ⟨coord, inj, ?_, ?_, ?_, ?_⟩
  · intro g
    let t := x (gapLeft word g)
    have hg : Reaches x t g := ⟨le_rfl, (order.gaps g).le⟩
    exact (compare t hg hg).mpr ((localOrder t).ordered g hg)
  · intro g k overlap before
    let t := max (x (gapLeft word g)) (x (gapLeft word k))
    have hg : Reaches x t g := ⟨le_max_left _ _, max_le (order.gaps g).le overlap.2.le⟩
    have hk : Reaches x t k := ⟨le_max_right _ _, max_le overlap.1.le (order.gaps k).le⟩
    exact (intervalOrder t hg hk).mpr ((localOrder t).contains hg hk overlap before)
  · intro j
    let t := x (markerPoint j)
    obtain ⟨left, right⟩ := left_right_reaches order (j := j) (atX := t) rfl
    have step := (localOrder t).step j rfl
    cases read : word.get j <;> cases phase : tunnelPhase first word.get j.castSucc <;>
      simpa only [read, phase, TunnelStep, disjointOrder t left right, disjointOrder t right left,
        intervalOrder t left right, intervalOrder t right left] using step
  · intro j k different same a b crossing
    let t := x (markerPoint j)
    obtain ⟨jl, jr⟩ := left_right_reaches order (j := j) (atX := t) rfl
    obtain ⟨kl, kr⟩ := left_right_reaches order (j := k) (atX := t) same.symm
    have agrees (p q : {p : Wall word.length // Reaches x t p.2}) :
        coord p.val < coord q.val ↔ (localOrder t).coord p.val < (localOrder t).coord q.val :=
      compare t p.property q.property
    have carried := (alternates_of_comparisons agrees
      ⟨(link word.get j a).1, jl⟩ ⟨(link word.get j a).2, jr⟩
      ⟨(link word.get k b).1, kl⟩ ⟨(link word.get k b).2, kr⟩).mp crossing
    exact (localOrder t).links j k different rfl same.symm a b carried

/-- Direction shared by the rays at one abscissa of a checked drawing. -/
noncomputable def rayDirection (first : Bool) (x : WordPoint word → Nat) (t : Nat) : Bool := by
  classical
  exact if h : ∃ j : Fin word.length, (word.get j).switchWalls = true ∧ x (markerPoint j) = t then
    leftBelow first word (Classical.choose h)
  else false

/-- At an actual ray, the direction chosen for its abscissa is its own direction. -/
theorem rayDirection_eq (first : Bool) (order : RayDiagram.WordDrawingOrder x height)
    (injective : Function.Injective height)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : RayDiagram.check (RayDiagram.drawWord x height) = true)
    {j : Fin word.length} (ray : (word.get j).switchWalls = true) :
    rayDirection first x (x (markerPoint j)) = leftBelow first word j := by
  let h : ∃ k : Fin word.length, (word.get k).switchWalls = true ∧
      x (markerPoint k) = x (markerPoint j) := ⟨j, ray, rfl⟩
  obtain ⟨letter, parity⟩ :=
    aligned_agree order injective stations checked (Classical.choose_spec h).1 ray (Classical.choose_spec h).2
  rw [rayDirection, dite_eq_left h]
  unfold leftBelow
  rw [letter, parity]

/-- The two gaps incident to a turn extend to the same horizontal side. -/
theorem incident_gaps_overlap_of_turn (order : RayDiagram.WordDrawingOrder x height)
    {j : Fin word.length} (isTurn : (word.get j).switchWalls = false) :
    GapOverlap x j.castSucc j.succ := by
  have turn : (toRay word[j.val]).isSome = false := (switchWalls_eq_isRay j).symm.trans isTurn
  have travelStep : goingRight word (j.val + 1) = !goingRight word j.val := by
    have step := runNumber_step (word := word) j.isLt
    simp only [turn, Bool.false_eq_true, ↓reduceIte] at step
    change (runNumber word (j.val + 1) % 2 == 0) = !(runNumber word j.val % 2 == 0)
    rw [step]
    by_cases even : runNumber word j.val % 2 = 0
    · have odd : (runNumber word j.val + 1) % 2 ≠ 0 := by omega
      simp [even, odd]
    · have odd : (runNumber word j.val + 1) % 2 = 0 := by omega
      simp [even, odd]
  have same : x (gapLeft word j.castSucc) = x (gapLeft word j.succ) ∨
      x (gapRight word j.castSucc) = x (gapRight word j.succ) := by
    have endpoint : j.castSucc.succ = j.succ.castSucc := Fin.ext rfl
    have next : goingRight word j.succ.val = !goingRight word j.castSucc.val := travelStep
    cases travel : goingRight word j.castSucc.val
    · left
      have after : goingRight word j.succ.val = true := next.trans (by rw [travel]; rfl)
      simpa only [gapLeft, travel, after, Bool.false_eq_true, ↓reduceIte] using congrArg x endpoint
    · right
      have after : goingRight word j.succ.val = false := next.trans (by rw [travel]; rfl)
      simpa only [gapRight, travel, after, Bool.false_eq_true, ↓reduceIte] using congrArg x endpoint
  have before := order.gaps j.castSucc
  have after := order.gaps j.succ
  unfold GapOverlap
  omega

/-- The component forest supplies simultaneously laminar tunnel intervals, all junction
directions, and noncrossing links at each abscissa. -/
theorem exists_laminar_coordinates (first : Bool)
    (order : RayDiagram.WordDrawingOrder x height) (injective : Function.Injective height)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : RayDiagram.check (RayDiagram.drawWord x height) = true) :
    ∃ coord : Wall word.length → Nat,
      Function.Injective coord ∧
      (∀ g, coord (false, g) < coord (true, g)) ∧
      (∀ {g k}, g ≠ k → LaminarTunnels (coordinateInterval coord g) (coordinateInterval coord k)) ∧
      (∀ {g k}, GapOverlap x g k → height (gapRun word g) < height (gapRun word k) →
        InsideTunnel (coordinateInterval coord g) (coordinateInterval coord k)) ∧
      (∀ j, TunnelStep (word.get j) (tunnelPhase first word.get j.castSucc)
        (coordinateInterval coord j.castSucc) (coordinateInterval coord j.succ)) ∧
      (∀ j k, j ≠ k → x (markerPoint j) = x (markerPoint k) →
        ∀ a b, ¬ linkCrosses coord (link word.get j a) (link word.get k b)) := by
  let direction := rayDirection first x
  obtain ⟨wall, inj, ordered, nested, separated, touch⟩ :=
    RayDiagram.Segment.exists_ordered_component_walls checked direction
  let seg := gapSegment order injective
  have level (g : Fin (word.length + 1)) :
      (seg g).height = height (gapRun word g) := gapSegment_height order injective g
  have segInjective : Function.Injective seg := gapSegment_injective order injective
  let coord (p : Wall word.length) := wall (p.1, seg p.2)
  have orderedGap (g : Fin (word.length + 1)) :
      (coordinateInterval coord g).1 < (coordinateInterval coord g).2 := ordered (seg g)
  have pair (g : Fin (word.length + 1)) : coordinateInterval coord g = (wall (false, seg g), wall (true, seg g)) := rfl
  have contains {g k : Fin (word.length + 1)} (overlap : GapOverlap x g k)
      (low : height (gapRun word g) < height (gapRun word k)) :
      InsideTunnel (coordinateInterval coord g) (coordinateInterval coord k) := by
    have h : (seg g).height < (seg k).height := by simpa only [level] using low
    exact nested (.of_overlap h.le overlap) (fun eq => h.ne (congrArg RayDiagram.Segment.height eq))
  have rayOrder (j : Fin word.length) (isRay : (word.get j).switchWalls = true) :
      if leftBelow first word j then
        BelowTunnel (coordinateInterval coord (leftTunnelColumn word j))
          (coordinateInterval coord (rightTunnelColumn word j))
      else BelowTunnel (coordinateInterval coord (rightTunnelColumn word j))
          (coordinateInterval coord (leftTunnelColumn word j)) := by
    let a := leftTunnelColumn word j
    let b := rightTunnelColumn word j
    obtain ⟨lEnd, rEnd⟩ := adjacent_ray_gaps j isRay
    obtain ⟨lRun, rRun⟩ := adjacent_ray_runs j isRay
    have ax : (seg a).right = x (markerPoint j) := congrArg x lEnd
    have bx : (seg b).left = x (markerPoint j) := congrArg x rEnd
    have la := (seg a).nonempty checked
    have ne : seg a ≠ seg b := by
      intro eq
      have leftEq := congrArg RayDiagram.Segment.left eq
      omega
    have h : (seg a).height = (seg b).height := by simp only [level, a, b, lRun, rRun]
    have ab : ¬ (seg a).Within (seg b) := fun p => ne (p.eq_of_height_eq checked h)
    have ba : ¬ (seg b).Within (seg a) := fun p => ne.symm (p.eq_of_height_eq checked h.symm)
    have d := rayDirection_eq first order injective stations checked isRay
    simpa only [direction, d, pair, BelowTunnel, a, b] using touch ab ba ax bx
  refine ⟨coord, ?_, fun g => ordered (seg g), ?_, contains, ?_, ?_⟩
  · intro p q eq
    obtain ⟨side, gap⟩ := Prod.mk.inj (inj eq)
    exact Prod.ext side (segInjective gap)
  · intro g k different
    have ne : seg g ≠ seg k := fun eq => different (segInjective eq)
    rw [pair g, pair k, LaminarTunnels]
    by_cases gk : (seg g).Within (seg k)
    · exact Or.inr (Or.inr (Or.inl (nested gk ne)))
    by_cases kg : (seg k).Within (seg g)
    · exact Or.inr (Or.inr (Or.inr (nested kg ne.symm)))
    exact (separated gk kg).elim Or.inl (fun h => Or.inr (Or.inl h))
  · intro j
    cases isRay : (word.get j).switchWalls
    · have overlap := incident_gaps_overlap_of_turn order isRay
      cases read : word.get j with
      | north => rw [read] at isRay; cases isRay
      | south => rw [read] at isRay; cases isRay
      | east =>
        simpa [read, TunnelStep] using contains overlap.symm (order.east j read)
      | west =>
        simpa [read, TunnelStep] using contains overlap (order.west j read)
    · exact step_of_ray_order first isRay (coordinateInterval coord) (rayOrder j isRay)
  · intro j k different same a b
    have rj : (word.get j).switchWalls = true := by
      by_contra bad
      have noRay : ∀ p : Fin word.length, x (markerPoint p) = x (markerPoint j) →
          (word.get p).switchWalls = false := fun p atP =>
        Bool.eq_false_iff.mpr fun rp => bad (at_ray stations rp atP rfl)
      exact different (markerPoint_injective (stations (station_of_no_ray_at noRay rfl) same))
    have rk := at_ray stations rj rfl same.symm
    have cmp (p q : Fin word.length) (rp : (word.get p).switchWalls = true)
        (rq : (word.get q).switchWalls = true) (aligned : x (markerPoint p) = x (markerPoint q))
        (lower : height (gapRun word p.castSucc) < height (gapRun word q.castSucc)) :
        InsideTunnel (coordinateInterval coord (leftTunnelColumn word p))
          (coordinateInterval coord (leftTunnelColumn word q)) ∧
        InsideTunnel (coordinateInterval coord (rightTunnelColumn word p))
          (coordinateInterval coord (rightTunnelColumn word q)) := by
      have lp := (left_column_terminal (x := x) rp rfl).1
      have lq := (left_column_terminal (x := x) rq aligned.symm).1
      have hp := (right_column_terminal (x := x) rp rfl).1
      have hq := (right_column_terminal (x := x) rq aligned.symm).1
      obtain ⟨pYL, pYR⟩ := adjacent_ray_runs p rp
      obtain ⟨qYL, qYR⟩ := adjacent_ray_runs q rq
      refine ⟨contains ?_ (by rwa [pYL, qYL]), contains ?_ (by rwa [pYR, qYR])⟩
      · unfold GapOverlap
        rw [lp, lq]
        exact ⟨lp ▸ order.gaps _, lq ▸ order.gaps _⟩
      · unfold GapOverlap
        rw [hp, hq]
        exact ⟨hq ▸ order.gaps _, hp ▸ order.gaps _⟩
    have apart (p : Fin word.length) (rp : (word.get p).switchWalls = true) :
        BelowTunnel (coordinateInterval coord (leftTunnelColumn word p))
          (coordinateInterval coord (rightTunnelColumn word p)) ∨
        BelowTunnel (coordinateInterval coord (rightTunnelColumn word p))
          (coordinateInterval coord (leftTunnelColumn word p)) := by
      have h := rayOrder p rp
      split at h
      · exact Or.inl h
      · exact Or.inr h
    have form := links_at_rays (coord := coord) rj rk a b
    dsimp only at form
    rw [form]
    have select (p : Bool) (g : Fin (word.length + 1)) :
        selectWall (coordinateInterval coord g) p = coord (p, g) := by
      cases p <;> rfl
    simp only [← select]
    let ap := if goingRight word j.val then a else !a
    let bp := if goingRight word k.val then b else !b
    let l := coordinateInterval coord (leftTunnelColumn word j)
    let r := coordinateInterval coord (rightTunnelColumn word j)
    let L := coordinateInterval coord (leftTunnelColumn word k)
    let R := coordinateInterval coord (rightTunnelColumn word k)
    change ¬ Alternates (selectWall l ap) (selectWall r (!ap)) (selectWall L bp) (selectWall R (!bp))
    have differentY : height (gapRun word j.castSucc) ≠ height (gapRun word k.castSucc) :=
      fun eq => different (ray_eq_of_same_height_and_x order.gaps injective rj rk eq same)
    rcases lt_or_gt_of_ne differentY with below | above
    · obtain ⟨ll, rr⟩ := cmp j k rj rk same below
      exact nested_links_noncrossing ll rr (orderedGap _) (orderedGap _) (apart k rk) ap bp
    · obtain ⟨ll, rr⟩ := cmp k j rk rj same.symm above
      have no := nested_links_noncrossing ll rr (orderedGap _) (orderedGap _) (apart j rj) bp ap
      intro crossing
      exact no (by simpa only [Alternates, or_comm] using crossing)

/-- If a gap passes through a junction, neither of its walls lies between
the endpoints of either link at the junction. Only the order on actual
overlaps is needed. -/
theorem through_gap_exposed
    (order : RayDiagram.WordDrawingOrder x height) (injective : Function.Injective height)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : RayDiagram.check (RayDiagram.drawWord x height) = true)
    (coord : Wall word.length → Nat)
    (ordered : ∀ g, coord (false, g) < coord (true, g))
    (contains : ∀ {g k}, GapOverlap x g k → height (gapRun word g) < height (gapRun word k) →
      InsideTunnel (coordinateInterval coord g) (coordinateInterval coord k))
    {j : Fin word.length} {g : Fin (word.length + 1)} (pass : InGap x (markerPoint j) g)
    (p q : Bool) :
    ¬ TunnelWallOrder.BetweenWalls (coord (link word.get j p).1) (coord (link word.get j p).2)
      (coord (q, g)) := by
  let y (k : Fin (word.length + 1)) := height (gapRun word k)
  have leftOverlap := RayDiagram.gap_overlap_at_end pass (order.gaps j.castSucc) (Or.inr rfl)
  have rightOverlap := RayDiagram.gap_overlap_at_end pass (order.gaps j.succ) (Or.inl rfl)
  have above (left : y j.castSucc < y g) (right : y j.succ < y g) :
      ¬ TunnelWallOrder.BetweenWalls (coord (link word.get j p).1) (coord (link word.get j p).2)
        (coord (q, g)) := by
    have l := contains leftOverlap.symm left
    have r := contains rightOverlap.symm right
    have lo := ordered j.castSucc
    have ro := ordered j.succ
    cases p <;> cases q <;> cases isRay : (word.get j).switchWalls <;>
      simp only [link, isRay, Bool.false_xor, Bool.true_xor, Bool.not_false, Bool.not_true,
        InsideTunnel, coordinateInterval, TunnelWallOrder.BetweenWalls] at l r ⊢ <;> omega
  cases isRay : (word.get j).switchWalls
  · have simple := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp checked).1).1
    have clear := (RayDiagram.simpleCenterline_drawWord_iff_of_order order injective stations).mp simple
    rcases RayDiagram.height_outside_turn_of_through order injective stations clear isRay pass with
      ⟨left, right⟩ | ⟨left, right⟩
    · exact above left right
    · have l := contains leftOverlap left
      have r := contains rightOverlap right
      have go := ordered g
      cases p <;> cases q <;>
        simp only [link, isRay, Bool.xor_false, InsideTunnel, coordinateInterval,
          TunnelWallOrder.BetweenWalls] at l r ⊢ <;> omega
  · have matched := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp checked).1).2
    have higher := through_higher order injective matched isRay pass
    apply above higher
    change height (gapRun word j.succ) < height (gapRun word g)
    rwa [← ray_same_run j isRay]

/-- Two crease links cannot cross if both gaps of one junction pass
through the other junction's abscissa. -/
theorem links_noncrossing_of_incident_through
    (order : RayDiagram.WordDrawingOrder x height) (injective : Function.Injective height)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : RayDiagram.check (RayDiagram.drawWord x height) = true)
    (coord : Wall word.length → Nat)
    (ordered : ∀ g, coord (false, g) < coord (true, g))
    (contains : ∀ {g k}, GapOverlap x g k → height (gapRun word g) < height (gapRun word k) →
      InsideTunnel (coordinateInterval coord g) (coordinateInterval coord k))
    {j k : Fin word.length}
    (passLeft : InGap x (markerPoint j) k.castSucc) (passRight : InGap x (markerPoint j) k.succ)
    (a b : Bool) :
    ¬ linkCrosses coord (link word.get j a) (link word.get k b) := by
  have left := through_gap_exposed order injective stations checked coord ordered contains passLeft a b
  have right := through_gap_exposed order injective stations checked coord ordered contains passRight a
    (b ^^ (word.get k).switchWalls)
  change ¬ TunnelWallOrder.BetweenWalls (coord (link word.get j a).1) (coord (link word.get j a).2)
    (coord (link word.get k b).1) at left
  change ¬ TunnelWallOrder.BetweenWalls (coord (link word.get j a).1) (coord (link word.get j a).2)
    (coord (link word.get k b).2) at right
  intro crosses
  unfold linkCrosses Alternates at crosses
  unfold TunnelWallOrder.BetweenWalls at left right
  simp only [Nat.min_def, Nat.max_def] at crosses
  split_ifs at crosses <;> omega

private theorem link_with_endpoint_on_tunnel_wall {lo hi p q a b : Nat}
    (pInside : lo < p ∧ p < hi) (qInside : lo < q ∧ q < hi)
    (onWall : a = lo ∨ a = hi) (outside : b < lo ∨ hi < b) :
    ¬ Alternates a b p q := by
  simp only [Alternates, Nat.min_def, Nat.max_def]
  split_ifs <;> omega

/-- A ray link cannot cross a link whose two tunnels lie inside one
of the ray's tunnels. The ray's other endpoint is in a disjoint tunnel. -/
theorem links_noncrossing_of_inside_ray_tunnel (coord : Wall word.length → Nat)
    (ordered : ∀ g, coord (false, g) < coord (true, g))
    {j k : Fin word.length} (ray : (word.get j).switchWalls = true)
    (apart : BelowTunnel (coordinateInterval coord j.castSucc) (coordinateInterval coord j.succ) ∨
      BelowTunnel (coordinateInterval coord j.succ) (coordinateInterval coord j.castSucc))
    {g : Fin (word.length + 1)} (branch : g = j.castSucc ∨ g = j.succ)
    (left : InsideTunnel (coordinateInterval coord k.castSucc) (coordinateInterval coord g))
    (right : InsideTunnel (coordinateInterval coord k.succ) (coordinateInterval coord g))
    (a b : Bool) : ¬ linkCrosses coord (link word.get j a) (link word.get k b) := by
  have inside {i : Fin (word.length + 1)}
      (nest : InsideTunnel (coordinateInterval coord i) (coordinateInterval coord g)) (side : Bool) :
      coord (false, g) < coord (side, i) ∧ coord (side, i) < coord (true, g) := by
    have walls := ordered i
    simp only [InsideTunnel, coordinateInterval] at nest
    cases side <;> omega
  have outside {i t : Fin (word.length + 1)} (side : Bool)
      (disjoint : BelowTunnel (coordinateInterval coord t) (coordinateInterval coord i) ∨
        BelowTunnel (coordinateInterval coord i) (coordinateInterval coord t)) :
      coord (side, i) < coord (false, t) ∨ coord (true, t) < coord (side, i) := by
    have walls := ordered i
    simp only [BelowTunnel, coordinateInterval] at disjoint
    cases side <;> omega
  have onWall (side : Bool) : coord (side, g) = coord (false, g) ∨ coord (side, g) = coord (true, g) := by
    cases side <;> simp
  have pInside := inside left b
  have qInside := inside right (b ^^ (word.get k).switchWalls)
  simp only [linkCrosses, link, ray, Bool.xor_true]
  rcases branch with rfl | rfl
  · exact link_with_endpoint_on_tunnel_wall pInside qInside (onWall a) (outside (!a) apart)
  · have no := link_with_endpoint_on_tunnel_wall pInside qInside (onWall (!a)) (outside a apart.symm)
    simpa only [Alternates, min_comm _ (coord (!a, j.succ)), max_comm _ (coord (!a, j.succ))] using no

/-- A higher ray tunnel passing through a junction encloses both
incident tunnels there, so the two junctions' links are noncrossing. -/
theorem links_noncrossing_of_through_ray_tunnel_above (first : Bool)
    (order : RayDiagram.WordDrawingOrder x height) (coord : Wall word.length → Nat)
    (ordered : ∀ g, coord (false, g) < coord (true, g))
    (contains : ∀ {g k}, GapOverlap x g k → height (gapRun word g) < height (gapRun word k) →
      InsideTunnel (coordinateInterval coord g) (coordinateInterval coord k))
    {j k : Fin word.length} (ray : (word.get j).switchWalls = true)
    (step : TunnelStep (word.get j) (tunnelPhase first word.get j.castSucc)
      (coordinateInterval coord j.castSucc) (coordinateInterval coord j.succ))
    {g : Fin (word.length + 1)} (branch : g = j.castSucc ∨ g = j.succ)
    (pass : InGap x (markerPoint k) g)
    (left : height (gapRun word k.castSucc) < height (gapRun word g))
    (right : height (gapRun word k.succ) < height (gapRun word g)) (a b : Bool) :
    ¬ linkCrosses coord (link word.get j a) (link word.get k b) := by
  have apart : BelowTunnel (coordinateInterval coord j.castSucc) (coordinateInterval coord j.succ) ∨
      BelowTunnel (coordinateInterval coord j.succ) (coordinateInterval coord j.castSucc) := by
    cases read : word.get j <;> cases phase : tunnelPhase first word.get j.castSucc <;>
      simp_all [TunnelStep, Junction.switchWalls]
  exact links_noncrossing_of_inside_ray_tunnel coord ordered ray apart branch
    (contains (RayDiagram.gap_overlap_at_end pass (order.gaps k.castSucc) (Or.inr rfl)).symm left)
    (contains (RayDiagram.gap_overlap_at_end pass (order.gaps k.succ) (Or.inl rfl)).symm right) a b

/-- Between two rays, a single incident gap passing through the other
marker suffices to rule out crossing. Matching forces that gap above
both incident gaps at the other marker. -/
theorem links_noncrossing_of_ray_tunnel_through_ray (first : Bool)
    (order : RayDiagram.WordDrawingOrder x height) (injective : Function.Injective height)
    (matched : RayDiagram.matchingRays (RayDiagram.drawWord x height) = true)
    (coord : Wall word.length → Nat) (ordered : ∀ g, coord (false, g) < coord (true, g))
    (contains : ∀ {g k}, GapOverlap x g k → height (gapRun word g) < height (gapRun word k) →
      InsideTunnel (coordinateInterval coord g) (coordinateInterval coord k))
    {j k : Fin word.length} (rayJ : (word.get j).switchWalls = true)
    (rayK : (word.get k).switchWalls = true)
    (step : TunnelStep (word.get j) (tunnelPhase first word.get j.castSucc)
      (coordinateInterval coord j.castSucc) (coordinateInterval coord j.succ))
    {g : Fin (word.length + 1)} (branch : g = j.castSucc ∨ g = j.succ)
    (pass : InGap x (markerPoint k) g) (a b : Bool) :
    ¬ linkCrosses coord (link word.get j a) (link word.get k b) := by
  have higher := through_higher order injective matched rayK pass
  exact links_noncrossing_of_through_ray_tunnel_above first order coord ordered contains rayJ step branch
    pass higher (by rwa [← ray_same_run k rayK]) a b

/-- Point indices sharing an abscissa have the same parity. At a
station they coincide, and at a ray this is the aligned-ray parity rule. -/
theorem coincident_point_parity (order : RayDiagram.WordDrawingOrder x height)
    (injective : Function.Injective height)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : RayDiagram.check (RayDiagram.drawWord x height) = true)
    {s t : WordPoint word} (same : x s = x t) : s.val % 2 = t.val % 2 := by
  by_cases ss : IsStation word s
  · rw [stations ss same]
  obtain ⟨j, js, rayJ⟩ := exists_ray_of_not_station ss
  have ts : ¬ IsStation word t := fun station => ss (stations station same.symm ▸ station)
  obtain ⟨k, kt, rayK⟩ := exists_ray_of_not_station ts
  rw [← js, ← kt] at same ⊢
  have parity := (aligned_agree order injective stations checked rayJ rayK same).2
  change (j.val + 1) % 2 = (k.val + 1) % 2
  omega

/-- A distinct abscissa of the same folded side is strictly inside or
strictly outside any gap incident to a junction. -/
theorem inside_or_outside_incident_gap (order : RayDiagram.WordDrawingOrder x height)
    (injective : Function.Injective height)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : RayDiagram.check (RayDiagram.drawWord x height) = true)
    {j k : Fin word.length} (different : x (markerPoint j) ≠ x (markerPoint k))
    (parity : j.val % 2 = k.val % 2) {g : Fin (word.length + 1)}
    (incident : g = j.castSucc ∨ g = j.succ) :
    InGap x (markerPoint k) g ∨ x (markerPoint k) < x (gapLeft word g) ∨
      x (gapRight word g) < x (markerPoint k) := by
  have notEndpoint (p : WordPoint word) (endpoint : p = g.castSucc ∨ p = g.succ) :
      x p ≠ x (markerPoint k) := by
    intro equal
    have parityP := coincident_point_parity order injective stations checked equal
    have pJ : p = markerPoint j := by
      apply Fin.ext
      rcases incident with rfl | rfl <;> rcases endpoint with rfl | rfl <;>
        simp only [markerPoint, Fin.val_succ, Fin.val_castSucc] at parityP ⊢ <;> omega
    exact different (pJ ▸ equal)
  have left := notEndpoint (gapLeft word g) (by
    cases direction : goingRight word g.val <;> simp [gapLeft, direction])
  have right := notEndpoint (gapRight word g) (by
    cases direction : goingRight word g.val <;> simp [gapRight, direction])
  have width := order.gaps g
  unfold InGap
  omega

end MapFolding.RayStationStack

namespace MapFolding.DiagramSeparator

open GluingCandidate StackAssembly

variable {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat} {atX : Nat}

/-- The exposure condition for joining blocks holds whenever the joining
gap in the relevant block passes through the internal junction. -/
theorem portExposed_of_through (separator : DiagramSeparator x atX)
    (order : RayDiagram.WordDrawingOrder x height) (injective : Function.Injective height)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : RayDiagram.check (RayDiagram.drawWord x height) = true)
    (rank : WallRanks word.length)
    (ordered : ∀ g, rank (false, g) < rank (true, g))
    (contains : ∀ {g k}, GapOverlap x g k → height (gapRun word g) < height (gapRun word k) →
      InsideTunnel (wallInterval rank g) (wallInterval rank k))
    {j k : Fin word.length} (joined : joinsBlocks (rightBlock x atX) j)
    (pass : InGap x (markerPoint k) (if rightBlock x atX k.castSucc then rightTunnelColumn word j
      else leftTunnelColumn word j)) (a b : Bool) :
    PortExposed (rightBlock x atX) rank (link word.get j a) (link word.get k b) := by
  have ends := separator.joiningEnds_at_ray joined a
  dsimp only at ends
  unfold PortExposed
  rw [ends]
  let p := if goingRight word j.val then a else !a
  change ¬ TunnelWallOrder.BetweenWalls (rank (link word.get k b).1).val (rank (link word.get k b).2).val
    (rank (if rightBlock x atX k.castSucc then (!p, rightTunnelColumn word j)
      else (p, leftTunnelColumn word j))).val
  cases side : rightBlock x atX k.castSucc
  · have through : InGap x (markerPoint k) (leftTunnelColumn word j) := by simpa only [side, Bool.false_eq_true,
      ↓reduceIte] using pass
    exact RayStationStack.through_gap_exposed order injective stations checked (fun w => (rank w).val)
      ordered contains through b p
  · have through : InGap x (markerPoint k) (rightTunnelColumn word j) := by simpa only [side, ↓reduceIte] using pass
    exact RayStationStack.through_gap_exposed order injective stations checked (fun w => (rank w).val)
      ordered contains through b (!p)


/-- At a separator, only internal junctions outside the corresponding
joining gap still require a port-exposure comparison. -/
theorem exists_joined_layout_of_outside_gap_exposure
    (separator : DiagramSeparator x atX) {first : Bool} {rank : WallRanks word.length}
    (order : RayDiagram.WordDrawingOrder x height) (injective : Function.Injective height)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : RayDiagram.check (RayDiagram.drawWord x height) = true)
    (ordered : ∀ i, rank (false, i) < rank (true, i))
    (laminar : ∀ {i j}, i ≠ j → rightBlock x atX i = rightBlock x atX j →
      LaminarTunnels (wallInterval rank i) (wallInterval rank j))
    (contains : ∀ {g k}, height (gapRun word g) < height (gapRun word k) → GapOverlap x g k →
      InsideTunnel (wallInterval rank g) (wallInterval rank k))
    (internalSteps : ∀ j, ¬ joinsBlocks (rightBlock x atX) j →
      TunnelStep (word.get j) (tunnelPhase first word.get j.castSucc)
        (wallInterval rank j.castSucc) (wallInterval rank j.succ))
    (joiningDirection : ∀ j, joinsBlocks (rightBlock x atX) j →
      RayStationStack.leftBelow first word j = true)
    (internalLinks : ∀ j k : Fin word.length, j ≠ k → j.val % 2 = k.val % 2 →
      ¬ joinsBlocks (rightBlock x atX) j →
      ¬ joinsBlocks (rightBlock x atX) k →
      rightBlock x atX j.castSucc = rightBlock x atX k.castSucc → ∀ a b,
        ¬ linkCrosses (fun p => (rank p).val) (link word.get j a) (link word.get k b))
    (outsideGapExposed : ∀ j k : Fin word.length, j.val % 2 = k.val % 2 →
      joinsBlocks (rightBlock x atX) j → ¬ joinsBlocks (rightBlock x atX) k →
      let g := if rightBlock x atX k.castSucc then rightTunnelColumn word j else leftTunnelColumn word j
      (x (markerPoint k) < x (gapLeft word g) ∨ x (gapRight word g) < x (markerPoint k)) → ∀ a b,
      PortExposed (rightBlock x atX) rank (link word.get j a) (link word.get k b)) :
    ∃ layout : TunnelWallOrder first word.get, RespectsTunnelNesting layout x height ∧
      ∀ a b, rightBlock x atX a = false → rightBlock x atX b = true →
        BelowTunnel (wallInterval layout.wallRank a) (wallInterval layout.wallRank b) := by
  refine separator.exists_joined_layout injective ordered laminar contains internalSteps
    joiningDirection internalLinks ?_
  intro j k parity joined internal a b
  let g := if rightBlock x atX k.castSucc then rightTunnelColumn word j else leftTunnelColumn word j
  have incident : g = j.castSucc ∨ g = j.succ := by
    cases side : rightBlock x atX k.castSucc <;> cases travel : goingRight word j.val <;>
      simp [g, side, travel, rightTunnelColumn, leftTunnelColumn]
  have different : x (markerPoint j) ≠ x (markerPoint k) := by
    intro same
    obtain ⟨ray, atJ⟩ := separator.joinsBlocks_iff.mp joined
    have rayK := RayStationStack.at_ray stations ray rfl same.symm
    exact internal (separator.joinsBlocks_iff.mpr ⟨rayK, same.symm.trans atJ⟩)
  rcases RayStationStack.inside_or_outside_incident_gap order injective stations checked
    different parity incident with pass | outside
  · exact separator.portExposed_of_through order injective stations checked rank ordered
      (fun overlap lower => contains lower overlap) joined pass a b
  · exact outsideGapExposed j k parity joined internal outside a b

end MapFolding.DiagramSeparator
