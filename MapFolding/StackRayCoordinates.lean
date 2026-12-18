import MapFolding.TunnelWalls
import MapFolding.CenterlineDrawing
import MapFolding.RayExtension

/-! Compatibility between the tunnel order of a stack and abscissas of a
ray diagram of its word. -/

namespace MapFolding

open GluingCandidate

variable {word : List Junction} {first : Bool}

/-- Overlap of the interiors of the segments assigned to two columns. -/
def GapOverlap (x : WordPoint word → Nat) (a b : Fin (word.length + 1)) : Prop :=
  x (gapLeft word a) < x (gapRight word b) ∧ x (gapLeft word b) < x (gapRight word a)

theorem GapOverlap.symm {x : WordPoint word → Nat} {a b : Fin (word.length + 1)}
    (overlap : GapOverlap x a b) : GapOverlap x b a :=
  ⟨overlap.2, overlap.1⟩

/-- A lower segment that overlaps a higher segment must use a tunnel
inside the higher segment's tunnel in the stack. -/
def RespectsTunnelNesting (layout : TunnelWallOrder first word.get)
    (x : WordPoint word → Nat) (height : RunIndex word → Nat) : Prop :=
  ∀ a b, height (gapRun word a) < height (gapRun word b) → GapOverlap x a b →
    InsideTunnel (wallInterval layout.wallRank a) (wallInterval layout.wallRank b)

/-- Rays at the same abscissa on different levels occupy the same folded side. -/
def AlignedRaysSameSide (x : WordPoint word → Nat) (height : RunIndex word → Nat) : Prop :=
  ∀ j k : Fin word.length, (word.get j).switchWalls = true → (word.get k).switchWalls = true →
    height (gapRun word k.castSucc) < height (gapRun word j.castSucc) →
    x (markerPoint j) = x (markerPoint k) → j.val % 2 = k.val % 2

/-- When two segments overlap at different run heights, their nesting
direction is fixed by their height order. -/
theorem inside_tunnel_iff_height_lt_of_overlap {layout : TunnelWallOrder first word.get}
    {x : WordPoint word → Nat} {height : RunIndex word → Nat}
    (contains : RespectsTunnelNesting layout x height) {a b : Fin (word.length + 1)}
    (overlap : GapOverlap x a b) (distinct : height (gapRun word a) ≠ height (gapRun word b)) :
    InsideTunnel (wallInterval layout.wallRank a) (wallInterval layout.wallRank b) ↔
      height (gapRun word a) < height (gapRun word b) := by
  refine ⟨fun inside => ?_, fun below => contains a b below overlap⟩
  rcases lt_or_gt_of_ne distinct with below | above
  · exact below
  · exact (Nat.lt_asymm inside.1 (contains b a above overlap.symm).1).elim

/-- A turn station lies outside any gap whose tunnel is strictly
between the two tunnels incident to the turn. -/
def AvoidsIntermediateTunnels (layout : TunnelWallOrder first word.get)
    (x : WordPoint word → Nat) : Prop :=
  ∀ j : Fin word.length, (word.get j).switchWalls = false → ∀ g : Fin (word.length + 1),
    let a := wallInterval layout.wallRank j.castSucc
    let b := wallInterval layout.wallRank j.succ
    let d := wallInterval layout.wallRank g
    TunnelWallOrder.BetweenTunnels d a b →
      ¬ InGap x (markerPoint j) g

/-- Exactly north and south junctions switch tunnel walls. -/
theorem switchWalls_eq_isRay (j : Fin word.length) :
    (word.get j).switchWalls = (toRay (word.get j)).isSome := by
  cases word.get j <;> rfl

/-- The columns on each side of a marker belong to the same run. -/
theorem ray_same_run (j : Fin word.length) (ray : (word.get j).switchWalls = true) :
    gapRun word j.castSucc = gapRun word j.succ := by
  apply Fin.ext
  change runNumber word j.val = runNumber word (j.val + 1)
  have step := runNumber_step (word := word) j.isLt
  have read : (toRay word[j.val]).isSome = true := (switchWalls_eq_isRay j).symm.trans ray
  simp only [read, ↓reduceIte, Nat.add_zero] at step
  exact step.symm

/-- The left gap ends at the ray, and the right gap starts there. -/
theorem adjacent_ray_gaps (j : Fin word.length) (ray : (word.get j).switchWalls = true) :
    gapRight word (leftTunnelColumn word j) = markerPoint j ∧
      gapLeft word (rightTunnelColumn word j) = markerPoint j := by
  have direction : goingRight word (j.val + 1) = goingRight word j.val :=
    congrArg (fun r : RunIndex word => r.val % 2 == 0) (ray_same_run j ray).symm
  cases travel : goingRight word j.val <;>
    simp [leftTunnelColumn, rightTunnelColumn, gapLeft, gapRight, markerPoint, direction, travel]

/-- Both geometric neighbors are on the run of the indexed ray. -/
theorem adjacent_ray_runs (j : Fin word.length) (ray : (word.get j).switchWalls = true) :
    gapRun word (leftTunnelColumn word j) = gapRun word j.castSucc ∧
      gapRun word (rightTunnelColumn word j) = gapRun word j.castSucc := by
  cases travel : goingRight word j.val <;>
    simp [leftTunnelColumn, rightTunnelColumn, travel, ← ray_same_run j ray]

/-- An upper ray cannot fall strictly inside a lower segment. That
segment would overlap the two disjoint tunnels at the upper marker. -/
theorem ray_not_in_lower_gap {layout : TunnelWallOrder first word.get}
    {x : WordPoint word → Nat} {height : RunIndex word → Nat}
    (ordered : ∀ g, x (gapLeft word g) < x (gapRight word g))
    (contains : RespectsTunnelNesting layout x height)
    {j : Fin word.length} (ray : (word.get j).switchWalls = true)
    {g : Fin (word.length + 1)} (lower : height (gapRun word g) < height (gapRun word j.castSucc)) :
    ¬ InGap x (markerPoint j) g := by
  intro mid
  obtain ⟨atLeft, atRight⟩ := adjacent_ray_gaps j ray
  obtain ⟨sameLeft, sameRight⟩ := adjacent_ray_runs j ray
  have leftOverlap : GapOverlap x g (leftTunnelColumn word j) := by
    have ahead := ordered (leftTunnelColumn word j)
    rw [atLeft] at ahead
    exact ⟨atLeft.symm ▸ mid.1, ahead.trans mid.2⟩
  have rightOverlap : GapOverlap x g (rightTunnelColumn word j) := by
    have after := ordered (rightTunnelColumn word j)
    rw [atRight] at after
    exact ⟨mid.1.trans after, atRight.symm ▸ mid.2⟩
  have inLeft := contains g (leftTunnelColumn word j) (sameLeft.symm ▸ lower) leftOverlap
  have inRight := contains g (rightTunnelColumn word j) (sameRight.symm ▸ lower) rightOverlap
  have separated := layout.disjoint_ray_columns j ray
  have walls : (wallInterval layout.wallRank g).1 < (wallInterval layout.wallRank g).2 := layout.ordered g
  dsimp only at separated
  unfold InsideTunnel BelowTunnel at *
  omega

/-- For aligned rays in stack-compatible coordinates, equality of their
markers is equivalent to equality of the cut parities. -/
theorem aligned_ray_labels_iff {layout : TunnelWallOrder first word.get}
    {x : WordPoint word → Nat} {height : RunIndex word → Nat}
    (ordered : ∀ g, x (gapLeft word g) < x (gapRight word g))
    (contains : RespectsTunnelNesting layout x height)
    {j k : Fin word.length} (top : (word.get j).switchWalls = true) (bottom : (word.get k).switchWalls = true)
    (lower : height (gapRun word k.castSucc) < height (gapRun word j.castSucc))
    (same : x (markerPoint j) = x (markerPoint k)) :
    word.get j = word.get k ↔ j.val % 2 = k.val % 2 := by
  obtain ⟨topLeft, topRight⟩ := adjacent_ray_gaps j top
  obtain ⟨bottomLeft, bottomRight⟩ := adjacent_ray_gaps k bottom
  obtain ⟨topRunLeft, topRunRight⟩ := adjacent_ray_runs j top
  obtain ⟨bottomRunLeft, bottomRunRight⟩ := adjacent_ray_runs k bottom
  apply layout.aligned_nested_rays_iff top
  · apply contains
    · rwa [bottomRunLeft, topRunLeft]
    · unfold GapOverlap
      rw [bottomLeft, topLeft, same]
      exact ⟨by simpa only [bottomLeft] using ordered (leftTunnelColumn word k),
        by simpa only [topLeft, same] using ordered (leftTunnelColumn word j)⟩
  · apply contains
    · rwa [bottomRunRight, topRunRight]
    · unfold GapOverlap
      rw [bottomRight, topRight, ← same]
      exact ⟨by simpa only [topRight] using ordered (rightTunnelColumn word j),
        by simpa only [bottomRight, ← same] using ordered (rightTunnelColumn word k)⟩

/-- Aligned rays on the same folded side carry the same marker. -/
theorem aligned_ray_labels {layout : TunnelWallOrder first word.get}
    {x : WordPoint word → Nat} {height : RunIndex word → Nat}
    (ordered : ∀ g, x (gapLeft word g) < x (gapRight word g))
    (contains : RespectsTunnelNesting layout x height)
    {j k : Fin word.length} (top : (word.get j).switchWalls = true) (bottom : (word.get k).switchWalls = true)
    (lower : height (gapRun word k.castSucc) < height (gapRun word j.castSucc))
    (parity : j.val % 2 = k.val % 2) (same : x (markerPoint j) = x (markerPoint k)) :
    word.get j = word.get k :=
  (aligned_ray_labels_iff ordered contains top bottom lower same).mpr parity

private def Brackets (a b x : Nat) : Prop :=
  (a ≤ x ∧ x ≤ b) ∨ (b ≤ x ∧ x ≤ a)

private theorem gap_brackets {x : WordPoint word → Nat} {a b : Fin (word.length + 1)} (order : a ≤ b)
    {v : Nat} (ends : Brackets (x a.castSucc) (x b.succ) v) :
    ∃ g : Fin (word.length + 1), a ≤ g ∧ g ≤ b ∧ Brackets (x g.castSucc) (x g.succ) v := by
  have scan (last : Nat) (early : a.val ≤ last) :
      ∀ bound : last < word.length + 1,
      let b' : Fin (word.length + 1) := ⟨last, bound⟩
      Brackets (x a.castSucc) (x b'.succ) v →
      ∃ g : Fin (word.length + 1), a.val ≤ g.val ∧ g.val ≤ last ∧ Brackets (x g.castSucc) (x g.succ) v := by
    induction last, early using Nat.le_induction with
    | base =>
      intro bound
      dsimp only
      intro atEnds
      exact ⟨a, Nat.le_refl _, Nat.le_refl _, atEnds⟩
    | succ i early ih =>
      intro bound
      dsimp only
      intro atEnds
      let prev : Fin (word.length + 1) := ⟨i, Nat.lt_of_succ_lt bound⟩
      let current : Fin (word.length + 1) := ⟨i + 1, bound⟩
      have shared : current.castSucc = prev.succ := rfl
      by_cases earlier : Brackets (x a.castSucc) (x prev.succ) v
      · obtain ⟨g, ga, gi, hit⟩ := ih prev.isLt earlier
        exact ⟨g, ga, gi.trans (Nat.le_succ _), hit⟩
      · refine ⟨current, early.trans (Nat.le_succ _), Nat.le_refl _, ?_⟩
        rw [shared]
        change Brackets (x a.castSucc) (x current.succ) v at atEnds
        unfold Brackets at *
        omega
  exact scan b.val order b.isLt ends

/-- A gap between the endpoint gaps of a run is on that run. -/
theorem gap_same_in_span {g i : Fin (word.length + 1)}
    (lo : firstRunGap g ≤ i) (hi : i ≤ lastRunGap g) : gapRun word i = gapRun word g := by
  apply Fin.ext
  have first := runNumber_mono word lo
  have last := runNumber_mono word hi
  exact Nat.le_antisymm (last.trans_eq (congrArg Fin.val (lastRunGap_same g)))
    ((congrArg Fin.val (firstRunGap_same g)).symm.le.trans first)

private theorem covered_run_has_gap {x : WordPoint word → Nat} (g : Fin (word.length + 1)) {v : Nat}
    (covered : x (runLeftPoint g).val ≤ v ∧ v ≤ x (runRightPoint g).val) :
    ∃ i : Fin (word.length + 1), firstRunGap g ≤ i ∧ i ≤ lastRunGap g ∧
      Brackets (x i.castSucc) (x i.succ) v := by
  have middle := gap_in_run (show gapRun word g = gapRun word g from rfl)
  apply gap_brackets (middle.1.trans middle.2)
  cases dir : goingRight word g.val
  · exact Or.inr (by simpa only [runLeftPoint, runRightPoint, dir, ↓reduceIte, Bool.false_eq_true] using covered)
  · exact Or.inl (by simpa only [runLeftPoint, runRightPoint, dir, ↓reduceIte] using covered)

/-- A run covering an abscissa has a gap whose closed interval contains it. -/
theorem covered_run_has_ordered_gap {x : WordPoint word → Nat}
    (ordered : ∀ i, x (gapLeft word i) < x (gapRight word i)) (g : Fin (word.length + 1)) {v : Nat}
    (covered : x (runLeftPoint g).val ≤ v ∧ v ≤ x (runRightPoint g).val) :
    ∃ i, gapRun word i = gapRun word g ∧ x (gapLeft word i) ≤ v ∧ v ≤ x (gapRight word i) := by
  obtain ⟨i, lo, hi, brackets⟩ := covered_run_has_gap g covered
  refine ⟨i, gap_same_in_span lo hi, ?_⟩
  have positive := ordered i
  cases heading : goingRight word i.val <;>
    simp [gapLeft, gapRight, heading] at positive ⊢ <;> unfold Brackets at brackets <;> omega

/-- If a lower run reaches the abscissa of an upper ray, there is a ray
marker on it. Without such a marker, the ray would lie inside a segment
that overlaps the two disjoint tunnels at the upper marker. -/
theorem ray_marker_in_covering_run {layout : TunnelWallOrder first word.get}
    {x : WordPoint word → Nat} {height : RunIndex word → Nat}
    (ordered : ∀ g, x (gapLeft word g) < x (gapRight word g))
    (contains : RespectsTunnelNesting layout x height)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    {j : Fin word.length} (ray : (word.get j).switchWalls = true)
    (g : Fin (word.length + 1)) (lower : height (gapRun word g) < height (gapRun word j.castSucc))
    (covered : x (runLeftPoint g).val ≤ x (markerPoint j) ∧
      x (markerPoint j) ≤ x (runRightPoint g).val) :
    ∃ k : Fin word.length, (word.get k).switchWalls = true ∧
      gapRun word k.castSucc = gapRun word g ∧ x (markerPoint k) = x (markerPoint j) := by
  let a := firstRunGap g
  let b := lastRunGap g
  obtain ⟨i, lo, hi, inside⟩ := covered_run_has_gap g covered
  have same := gap_same_in_span lo hi
  have gapLower : height (gapRun word i) < height (gapRun word j.castSucc) := by rwa [same]
  have notInside := ray_not_in_lower_gap ordered contains ray gapLower
  have atEnd : x i.castSucc = x (markerPoint j) ∨ x i.succ = x (markerPoint j) := by
    have orderI := ordered i
    cases dir : goingRight word i.val <;>
      simp only [InGap, gapLeft, gapRight, dir, ↓reduceIte, Bool.false_eq_true] at notInside orderI <;>
      unfold Brackets at inside <;> omega
  obtain ⟨p, fromA, toB, atPoint⟩ :
      ∃ p : WordPoint word, a.val ≤ p.val ∧ p.val ≤ b.val + 1 ∧ x p = x (markerPoint j) := by
    rcases atEnd with e | e
    · exact ⟨i.castSucc, lo, (show i.val ≤ b.val from hi).trans (Nat.le_succ _), e⟩
    · exact ⟨i.succ, (show a.val ≤ i.val from lo).trans (Nat.le_succ _), Nat.succ_le_succ hi, e⟩
  have notStation : ¬ IsStation word (markerPoint j) :=
    markerPoint_not_station ((switchWalls_eq_isRay j).symm.trans ray)
  have notFirst : p ≠ a.castSucc := by
    rintro rfl
    exact notStation (stations (firstRunGap_isStation g) atPoint ▸ firstRunGap_isStation g)
  have notLast : p ≠ b.succ := by
    rintro rfl
    exact notStation (stations (lastRunGap_isStation g) atPoint ▸ lastRunGap_isStation g)
  have firstLt : a.val < p.val := lt_of_le_of_ne fromA (fun eq => notFirst (Fin.ext eq.symm))
  have lastLt : p.val < b.val + 1 := lt_of_le_of_ne toB (fun eq => notLast (Fin.ext eq))
  let k : Fin word.length := ⟨p.val - 1, by have := b.isLt; omega⟩
  have atMarker : markerPoint k = p := Fin.ext (by change p.val - 1 + 1 = p.val; omega)
  have before : gapRun word k.castSucc = gapRun word g := gap_same_in_span
    (show a ≤ k.castSucc from by change a.val ≤ p.val - 1; omega)
    (show k.castSucc ≤ b from by change p.val - 1 ≤ b.val; omega)
  have after : gapRun word k.succ = gapRun word g := gap_same_in_span
    (show a ≤ k.succ from by change a.val ≤ p.val - 1 + 1; omega)
    (show k.succ ≤ b from by change p.val - 1 + 1 ≤ b.val; omega)
  have sameRun : runNumber word (k.val + 1) = runNumber word k.val :=
    congrArg Fin.val (after.trans before.symm)
  have isRay : (word.get k).switchWalls = true := by
    rw [switchWalls_eq_isRay]
    by_contra h
    have step := runNumber_step (word := word) k.isLt
    have absent : (toRay word[k.val]).isSome = false := Bool.eq_false_iff.mpr h
    rw [absent] at step
    change runNumber word (k.val + 1) = runNumber word k.val + 1 at step
    omega
  exact ⟨k, isRay, before, by rwa [atMarker]⟩

private theorem matching_ray_on_covering_run_of_parity {layout : TunnelWallOrder first word.get}
    {x : WordPoint word → Nat} {height : RunIndex word → Nat}
    (ordered : ∀ g, x (gapLeft word g) < x (gapRight word g))
    (contains : RespectsTunnelNesting layout x height)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (sameSide : AlignedRaysSameSide x height)
    {j : Fin word.length} (ray : (word.get j).switchWalls = true)
    (g : Fin (word.length + 1)) (lower : height (gapRun word g) < height (gapRun word j.castSucc))
    (covered : x (runLeftPoint g).val ≤ x (markerPoint j) ∧
      x (markerPoint j) ≤ x (runRightPoint g).val) :
    ∃ k : Fin word.length, word.get k = word.get j ∧
      gapRun word k.castSucc = gapRun word g ∧ x (markerPoint k) = x (markerPoint j) := by
  obtain ⟨k, rayK, sameRun, atPoint⟩ :=
    ray_marker_in_covering_run ordered contains stations ray g lower covered
  have lowerK : height (gapRun word k.castSucc) < height (gapRun word j.castSucc) := by rwa [sameRun]
  have marker := aligned_ray_labels ordered contains ray rayK lowerK
    (sameSide j k ray rayK lowerK atPoint.symm) atPoint.symm
  exact ⟨k, marker.symm, sameRun, atPoint⟩

/-- The marker on a covering run has the upper ray's label when aligned
markers lie on the same folded side. -/
theorem matching_ray_on_covering_run {layout : TunnelWallOrder first word.get}
    {x : WordPoint word → Nat} {height : RunIndex word → Nat}
    (ordered : ∀ g, x (gapLeft word g) < x (gapRight word g))
    (contains : RespectsTunnelNesting layout x height)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (sameSide : ∀ j k : Fin word.length, (word.get j).switchWalls = true → (word.get k).switchWalls = true →
      x (markerPoint j) = x (markerPoint k) → j.val % 2 = k.val % 2)
    {j : Fin word.length} (ray : (word.get j).switchWalls = true)
    (g : Fin (word.length + 1)) (lower : height (gapRun word g) < height (gapRun word j.castSucc))
    (covered : x (runLeftPoint g).val ≤ x (markerPoint j) ∧
      x (markerPoint j) ≤ x (runRightPoint g).val) :
    ∃ k : Fin word.length, word.get k = word.get j ∧
      gapRun word k.castSucc = gapRun word g ∧ x (markerPoint k) = x (markerPoint j) :=
  matching_ray_on_covering_run_of_parity ordered contains stations
    (fun a b aRay bRay _ => sameSide a b aRay bRay) ray g lower covered

namespace RayDiagram

/-- Each connector joins the two runs incident to its indexed turn. -/
theorem drawn_connector_turn {x : WordPoint word → Nat} {height : RunIndex word → Nat}
    (order : WordDrawingOrder x height)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    {pair : Run × Run} (mem : pair ∈ (drawWord x height).zip (drawWord x height).tail) :
    ∃ j : Fin word.length, (word.get j).switchWalls = false ∧
      pair.1.finish = x (markerPoint j) ∧ pair.1.height = height (gapRun word j.castSucc) ∧
      pair.2.height = height (gapRun word j.succ) := by
  obtain ⟨aMem, bMem⟩ := List.of_mem_zip mem
  obtain ⟨a, aHeight, _, aFinish⟩ := drawWord_run_endpoints aMem
  obtain ⟨b, bHeight, bStart, _⟩ := drawWord_run_endpoints (List.mem_of_mem_tail bMem)
  have meet := ((drawWord_localGeometry_of_order order).2.2 pair mem).1
  have shared : (lastRunGap a).succ = (firstRunGap b).castSucc :=
    stations (lastRunGap_isStation a) (aFinish.symm.trans (meet.trans bStart))
  let j : Fin word.length := ⟨(lastRunGap a).val, by
    have idx : (lastRunGap a).val + 1 = (firstRunGap b).val := congrArg Fin.val shared
    have bound := (firstRunGap b).isLt
    omega⟩
  have atMarker : (lastRunGap a).succ = markerPoint j := rfl
  have turn : (word.get j).switchWalls = false := by
    apply Bool.eq_false_iff.mpr
    intro ray
    exact markerPoint_not_station ((switchWalls_eq_isRay j).symm.trans ray)
      (atMarker ▸ lastRunGap_isStation a)
  have leftGap : j.castSucc = lastRunGap a := rfl
  have rightGap : j.succ = firstRunGap b := Fin.ext (congrArg (fun p : WordPoint word => p.val) shared)
  refine ⟨j, turn, aFinish.trans (congrArg x atMarker), ?_, ?_⟩
  · rw [leftGap, lastRunGap_same]
    exact aHeight
  · rw [rightGap, firstRunGap_same]
    exact bHeight

/-- A gap passing through the endpoint of another gap overlaps it. -/
theorem gap_overlap_at_end {x : WordPoint word → Nat} {s : WordPoint word}
    {g a : Fin (word.length + 1)} (inside : InGap x s g)
    (order : x (gapLeft word a) < x (gapRight word a))
    (endpoint : s = a.castSucc ∨ s = a.succ) : GapOverlap x g a := by
  cases dir : goingRight word a.val <;> rcases endpoint with rfl | rfl <;>
    simp only [GapOverlap, InGap, gapLeft, gapRight, dir, Bool.false_eq_true, ↓reduceIte] at inside order ⊢ <;> omega

private theorem between_tunnels_iff_height {layout : TunnelWallOrder first word.get}
    {x : WordPoint word → Nat} {height : RunIndex word → Nat}
    (contains : RespectsTunnelNesting layout x height) {a b g : Fin (word.length + 1)}
    (overlapA : GapOverlap x g a) (overlapB : GapOverlap x g b)
    (neA : height (gapRun word g) ≠ height (gapRun word a))
    (neB : height (gapRun word g) ≠ height (gapRun word b)) :
    TunnelWallOrder.BetweenTunnels (wallInterval layout.wallRank g)
        (wallInterval layout.wallRank a) (wallInterval layout.wallRank b) ↔
      min (height (gapRun word a)) (height (gapRun word b)) < height (gapRun word g) ∧
        height (gapRun word g) < max (height (gapRun word a)) (height (gapRun word b)) := by
  rw [TunnelWallOrder.BetweenTunnels,
    inside_tunnel_iff_height_lt_of_overlap contains overlapA.symm neA.symm,
    inside_tunnel_iff_height_lt_of_overlap contains overlapB neB,
    inside_tunnel_iff_height_lt_of_overlap contains overlapB.symm neB.symm,
    inside_tunnel_iff_height_lt_of_overlap contains overlapA neA]
  omega

/-- Avoiding intermediate tunnels at the turn stations suffices for
clearance of the vertical connectors. -/
theorem connectorsClear_drawWord_of_stack {layout : TunnelWallOrder first word.get}
    {x : WordPoint word → Nat} {height : RunIndex word → Nat} (order : WordDrawingOrder x height)
    (contains : RespectsTunnelNesting layout x height)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (avoids : AvoidsIntermediateTunnels layout x) :
    ConnectorsClear (drawWord x height) := by
  intro pair mem r rMem above below
  obtain ⟨j, turn, finish, aHeight, bHeight⟩ := drawn_connector_turn order stations mem
  obtain ⟨g, h, l, r'⟩ := drawWord_run_span_of_gaps order.gaps rMem
  apply Bool.eq_false_iff.mpr
  intro covered
  have weak : x (runLeftPoint g).val ≤ x (markerPoint j) ∧
      x (markerPoint j) ≤ x (runRightPoint g).val := by
    simpa [Run.covers, finish, l, r'] using covered
  obtain ⟨i, lo, hi, brackets⟩ := covered_run_has_gap g weak
  have iHeight : r.height = height (gapRun word i) := h.trans (congrArg height (gap_same_in_span lo hi)).symm
  have station : IsStation word (markerPoint j) := by
    have notRay : (toRay word[j.val]).isSome = false := (switchWalls_eq_isRay j).symm.trans turn
    cases read : word[j.val] <;> simp [read, toRay] at notRay
    all_goals simp [IsStation, markerPoint, read]
  have leftNe : x i.castSucc ≠ x (markerPoint j) := by
    intro same
    have point := stations station same.symm
    have iEq : i = j.succ := Fin.ext (congrArg (fun p : WordPoint word => p.val) point.symm)
    have sameHeight : r.height = pair.2.height := by rw [iHeight, iEq, bHeight]
    rw [sameHeight] at above below
    omega
  have rightNe : x i.succ ≠ x (markerPoint j) := by
    intro same
    have point := stations station same.symm
    have iEq : i = j.castSucc := Fin.ext (Nat.succ.inj (congrArg (fun p : WordPoint word => p.val) point.symm))
    have sameHeight : r.height = pair.1.height := by rw [iHeight, iEq, aHeight]
    rw [sameHeight] at above below
    omega
  have inGap : InGap x (markerPoint j) i := by
    have nonempty := order.gaps i
    cases dir : goingRight word i.val <;>
      simp only [InGap, gapLeft, gapRight, dir, ↓reduceIte, Bool.false_eq_true] at nonempty ⊢ <;>
      unfold Brackets at brackets <;> omega
  have overlapsA : GapOverlap x i j.castSucc :=
    gap_overlap_at_end inGap (order.gaps j.castSucc) (Or.inr rfl)
  have overlapsB : GapOverlap x i j.succ :=
    gap_overlap_at_end inGap (order.gaps j.succ) (Or.inl rfl)
  apply avoids j turn i ?_ inGap
  rw [iHeight, aHeight, bHeight] at above below
  exact (between_tunnels_iff_height contains overlapsA overlapsB (by omega) (by omega)).mpr ⟨above, below⟩

/-- At a clear turn, a through gap is strictly above both incident runs
or strictly below both. -/
theorem height_outside_turn_of_through
    {x : WordPoint word → Nat} {height : RunIndex word → Nat} (order : WordDrawingOrder x height)
    (injectiveHeight : Function.Injective height)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (clear : ConnectorsClear (drawWord x height))
    {j : Fin word.length} (turn : (word.get j).switchWalls = false)
    {i : Fin (word.length + 1)} (inside : InGap x (markerPoint j) i) :
    (height (gapRun word j.castSucc) < height (gapRun word i) ∧
      height (gapRun word j.succ) < height (gapRun word i)) ∨
    (height (gapRun word i) < height (gapRun word j.castSucc) ∧
      height (gapRun word i) < height (gapRun word j.succ)) := by
  have notRay : (toRay word[j.val]).isSome = false := (switchWalls_eq_isRay j).symm.trans turn
  obtain ⟨pair, mem, finish⟩ := drawWord_turn_pair x height j notRay
  obtain ⟨k, _, finishK, aHeight, bHeight⟩ := drawn_connector_turn order stations mem
  have atStation : IsStation word (markerPoint j) := by
    cases read : word[j.val] <;> simp [read, toRay] at notRay
    all_goals simp [IsStation, markerPoint, read]
  have samePoint := stations atStation (finish.symm.trans finishK)
  have eq : j = k := Fin.ext (Nat.succ.inj (congrArg Fin.val samePoint))
  subst k
  obtain ⟨r, rMem, rHeight, left, right⟩ := drawWord_run_of_gap_of_order order.gaps injectiveHeight i
  have edge := Horizontal.gap_in_run_span_of_gaps order.gaps i
  have lo : r.left < x (markerPoint j) := by rw [left]; exact edge.1.trans_lt inside.1
  have hi : x (markerPoint j) < r.right := by rw [right]; exact inside.2.trans_le edge.2
  have avoidStart : x (markerPoint j) ≠ r.start := by
    intro eq
    rw [eq, Run.left] at lo
    rw [eq, Run.right] at hi
    omega
  have avoidFinish : x (markerPoint j) ≠ r.finish := by
    intro eq
    rw [eq, Run.left] at lo
    rw [eq, Run.right] at hi
    omega
  have aMem := (List.of_mem_zip mem).1
  have bMem := List.mem_of_mem_tail (List.of_mem_zip mem).2
  have meet := ((drawWord_localGeometry_of_order order).2.2 pair mem).1
  have neA : height (gapRun word i) ≠ height (gapRun word j.castSucc) := by
    intro same
    have runEq := drawWord_run_eq_of_height injectiveHeight rMem aMem (rHeight.trans (same.trans aHeight.symm))
    exact avoidFinish (finish.symm.trans (congrArg Run.finish runEq).symm)
  have neB : height (gapRun word i) ≠ height (gapRun word j.succ) := by
    intro same
    have runEq := drawWord_run_eq_of_height injectiveHeight rMem bMem (rHeight.trans (same.trans bHeight.symm))
    exact avoidStart (finish.symm.trans (meet.trans (congrArg Run.start runEq).symm))
  have covered : r.covers pair.1.finish = true := by simp [Run.covers, finish, lo.le, hi.le]
  have notBetween : ¬ (min (height (gapRun word j.castSucc)) (height (gapRun word j.succ)) <
      height (gapRun word i) ∧ height (gapRun word i) <
        max (height (gapRun word j.castSucc)) (height (gapRun word j.succ))) := by
    rw [← rHeight, ← aHeight, ← bHeight]
    rintro ⟨above, below⟩
    rw [clear pair mem r rMem above below] at covered
    contradiction
  omega

/-- In a stack-compatible drawing, a segment cannot pass through a
turn station while its tunnel lies between the two incident tunnels. -/
theorem avoidsIntermediateTunnels_of_connectorsClear {layout : TunnelWallOrder first word.get}
    {x : WordPoint word → Nat} {height : RunIndex word → Nat} (order : WordDrawingOrder x height)
    (injectiveHeight : Function.Injective height)
    (contains : RespectsTunnelNesting layout x height)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (clear : ConnectorsClear (drawWord x height)) : AvoidsIntermediateTunnels layout x := by
  intro j turn i
  dsimp only
  intro between inside
  have outside := height_outside_turn_of_through order injectiveHeight stations clear turn inside
  have overlapsA := gap_overlap_at_end inside (order.gaps j.castSucc) (Or.inr rfl)
  have overlapsB := gap_overlap_at_end inside (order.gaps j.succ) (Or.inl rfl)
  have aboveBelow := (between_tunnels_iff_height contains overlapsA overlapsB (by omega) (by omega)).mp between
  omega

/-- For compatible coordinates, connector clearance checks precisely
the absence of intermediate tunnels crossing turn stations. -/
theorem connectorsClear_iff_avoidsIntermediateTunnels {layout : TunnelWallOrder first word.get}
    {x : WordPoint word → Nat} {height : RunIndex word → Nat} (order : WordDrawingOrder x height)
    (injectiveHeight : Function.Injective height)
    (contains : RespectsTunnelNesting layout x height)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t) :
    ConnectorsClear (drawWord x height) ↔ AvoidsIntermediateTunnels layout x :=
  ⟨avoidsIntermediateTunnels_of_connectorsClear order injectiveHeight contains stations,
    connectorsClear_drawWord_of_stack order contains stations⟩

private theorem matchingRays_drawWord_of_parity {layout : TunnelWallOrder first word.get}
    {x : WordPoint word → Nat} {height : RunIndex word → Nat} (order : WordDrawingOrder x height)
    (injectiveHeight : Function.Injective height)
    (contains : RespectsTunnelNesting layout x height)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (sameSide : AlignedRaysSameSide x height) :
    matchingRays (drawWord x height) = true := by
  simp only [matchingRays, List.all_eq_true]
  intro top topMem mark markMem bottom bottomMem
  by_cases reaches : bottom.height < top.height ∧ bottom.covers mark.1 = true
  · obtain ⟨j, color, read, topHeight, atMark⟩ := drawWord_mark_origin_of_order order topMem markMem
    obtain ⟨g, bottomHeight, left, right⟩ := drawWord_run_span_of_gaps order.gaps bottomMem
    have ray : (word.get j).switchWalls = true := by rw [switchWalls_eq_isRay, show toRay (word.get j) = some color from read]; rfl
    have lower : height (gapRun word g) < height (gapRun word j.castSucc) := by
      simpa only [bottomHeight, topHeight] using reaches.1
    have covered : x (runLeftPoint g).val ≤ x (markerPoint j) ∧
        x (markerPoint j) ≤ x (runRightPoint g).val := by
      simpa [Run.covers, atMark, left, right] using reaches.2
    obtain ⟨k, sameColor, sameRun, samePoint⟩ :=
      matching_ray_on_covering_run_of_parity order.gaps contains stations sameSide ray g lower covered
    have readBottom : toRay word[k.val] = some color := by
      change toRay (word.get k) = some color
      rwa [sameColor]
    obtain ⟨r, rMem, rHeight, rMark⟩ := drawWord_mark_of_order order readBottom
    have sameHeight : r.height = bottom.height := by rw [rHeight, bottomHeight, sameRun]
    have sameRunDrawing := drawWord_run_eq_of_height injectiveHeight rMem bottomMem sameHeight
    have bottomMark : mark ∈ bottom.marks := by simpa [sameRunDrawing, samePoint, atMark] using rMark
    simpa [reaches.1, reaches.2] using bottomMark
  · by_cases lower : bottom.height < top.height
    · have below : bottom.covers mark.1 = false := Bool.eq_false_iff.mpr fun h => reaches ⟨lower, h⟩
      simp [lower, below]
    · simp [lower]

/-- Stack-compatible abscissas give the matching-ray check for the drawn
word. The color of a matched ray follows from the stack order. -/
theorem matchingRays_drawWord_of_stack {layout : TunnelWallOrder first word.get}
    {x : WordPoint word → Nat} {height : RunIndex word → Nat} (order : WordDrawingOrder x height)
    (injectiveHeight : Function.Injective height)
    (contains : RespectsTunnelNesting layout x height)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (sameSide : ∀ j k : Fin word.length, (word.get j).switchWalls = true → (word.get k).switchWalls = true →
      x (markerPoint j) = x (markerPoint k) → j.val % 2 = k.val % 2) :
    matchingRays (drawWord x height) = true :=
  matchingRays_drawWord_of_parity order injectiveHeight contains stations
    (fun a b aRay bRay _ => sameSide a b aRay bRay)

/-- In a drawing with matching rays, aligned markers at different
heights carry the same letter. -/
theorem aligned_labels_of_matchingRays
    {x : WordPoint word → Nat} {height : RunIndex word → Nat} (order : WordDrawingOrder x height)
    (matchedRays : matchingRays (drawWord x height) = true)
    {j k : Fin word.length} (jRay : (word.get j).switchWalls = true) (kRay : (word.get k).switchWalls = true)
    (lower : height (gapRun word k.castSucc) < height (gapRun word j.castSucc))
    (same : x (markerPoint j) = x (markerPoint k)) : word.get j = word.get k := by
  have read (i : Fin word.length) (ray : (word.get i).switchWalls = true) :
      ∃ color, toRay word[i.val] = some color := by
    have someRay : (toRay word[i.val]).isSome = true := (switchWalls_eq_isRay i).symm.trans ray
    exact Option.isSome_iff_exists.mp someRay
  obtain ⟨a, readA⟩ := read j jRay
  obtain ⟨b, readB⟩ := read k kRay
  obtain ⟨t, tMem, tHeight, tMark⟩ := drawWord_mark_of_order order readA
  obtain ⟨s, sMem, sHeight, sMark⟩ := drawWord_mark_of_order order readB
  have sOrdered := (drawWord_localGeometry_of_order order).2.1 s sMem
  have within := s.mark_inside sOrdered sMark
  have sCovers : s.covers (x (markerPoint j)) = true := by
    rw [same]
    simp [Run.covers, within.1.le, within.2.le]
  have below : s.height < t.height := by simpa only [sHeight, tHeight] using lower
  have matched := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp matchedRays t tMem)
    (x (markerPoint j), a) tMark) s sMem
  have sameMark : (x (markerPoint k), a) ∈ s.marks := by
    have atJ : (x (markerPoint j), a) ∈ s.marks := by simpa [below, sCovers] using matched
    simpa only [same] using atJ
  have atMark (m : Nat × RayMatching.Ray) (hm : m ∈ s.marks) : m ∈ s.marksLeftToRight := by
    cases heading : s.forward <;> simpa [Run.marksLeftToRight, heading] using hm
  have orderedCoords : (s.marksLeftToRight.map Prod.fst).Nodup :=
    (List.pairwise_map.mpr (s.marks_increasing sOrdered)).imp Nat.ne_of_lt
  have eqMark : (x (markerPoint k), a) = (x (markerPoint k), b) :=
    List.inj_on_of_nodup_map orderedCoords (atMark _ sameMark) (atMark _ sMark) rfl
  have sameColor : a = b := congrArg Prod.snd eqMark
  have readEq : toRay word[j.val] = toRay word[k.val] :=
    readA.trans ((congrArg some sameColor).trans readB.symm)
  change word[j.val] = word[k.val]
  cases ja : word[j.val] <;> cases kb : word[k.val] <;>
    simp [ja, kb, toRay, Junction.switchWalls] at readEq jRay kRay ⊢

/-- In stack-compatible coordinates, matching rays are precisely the
aligned rays that occupy the same folded side. -/
theorem matchingRays_drawWord_iff_aligned_parity {layout : TunnelWallOrder first word.get}
    {x : WordPoint word → Nat} {height : RunIndex word → Nat} (order : WordDrawingOrder x height)
    (injectiveHeight : Function.Injective height)
    (contains : RespectsTunnelNesting layout x height)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t) :
    matchingRays (drawWord x height) = true ↔ AlignedRaysSameSide x height := by
  refine ⟨?_, matchingRays_drawWord_of_parity order injectiveHeight contains stations⟩
  intro matchedRays j k jRay kRay lower same
  exact (aligned_ray_labels_iff order.gaps contains jRay kRay lower same).mp
    (aligned_labels_of_matchingRays order matchedRays jRay kRay lower same)

/-- Under overlap nesting and separated stations, validity is exactly
turn clearance in the stack, parity at aligned rays, and balance. -/
theorem check_drawWord_iff_stack_constraints {layout : TunnelWallOrder first word.get}
    {x : WordPoint word → Nat} {height : RunIndex word → Nat} (order : WordDrawingOrder x height)
    (injectiveHeight : Function.Injective height)
    (contains : RespectsTunnelNesting layout x height)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t) :
    check (drawWord x height) = true ↔
      AvoidsIntermediateTunnels layout x ∧ AlignedRaysSameSide x height ∧
      balancedSegments (drawWord x height) = true := by
  simp only [check, Bool.and_eq_true, and_assoc,
    simpleCenterline_drawWord_iff_of_order order injectiveHeight stations,
    connectorsClear_iff_avoidsIntermediateTunnels order injectiveHeight contains stations,
    matchingRays_drawWord_iff_aligned_parity order injectiveHeight contains stations]

/-- For coordinates compatible with a stack, clearance and balance are
the remaining checks for the drawn word. -/
theorem check_drawWord_iff_of_stack {layout : TunnelWallOrder first word.get}
    {x : WordPoint word → Nat} {height : RunIndex word → Nat} (order : WordDrawingOrder x height)
    (injectiveHeight : Function.Injective height)
    (contains : RespectsTunnelNesting layout x height)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (sameSide : ∀ j k : Fin word.length, (word.get j).switchWalls = true → (word.get k).switchWalls = true →
      x (markerPoint j) = x (markerPoint k) → j.val % 2 = k.val % 2) :
    check (drawWord x height) = true ↔
      ConnectorsClear (drawWord x height) ∧ balancedSegments (drawWord x height) = true := by
  simp only [check, Bool.and_eq_true, matchingRays_drawWord_of_stack order injectiveHeight contains stations sameSide,
    and_true, simpleCenterline_drawWord_iff_of_order order injectiveHeight stations]

/-- The nesting and separation constraints ensure the first two
ray-diagram conditions. If the drawn segments have zero visible
imbalance wherever constrained, the drawing is a valid diagram. -/
theorem exists_diagram_of_stack_coordinates {layout : TunnelWallOrder first word.get}
    {x : WordPoint word → Nat} {height : RunIndex word → Nat} (order : WordDrawingOrder x height)
    (injectiveHeight : Function.Injective height)
    (contains : RespectsTunnelNesting layout x height)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (sameSide : ∀ j k : Fin word.length, (word.get j).switchWalls = true → (word.get k).switchWalls = true →
      x (markerPoint j) = x (markerPoint k) → j.val % 2 = k.val % 2)
    (avoids : AvoidsIntermediateTunnels layout x)
    (balance : balancedSegments (drawWord x height) = true) :
    ∃ runs : List Run, RayDiagram.word runs = word ∧ check runs = true :=
  ⟨drawWord x height, word_drawWord_of_order order,
    (check_drawWord_iff_of_stack order injectiveHeight contains stations sameSide).mpr
      ⟨connectorsClear_drawWord_of_stack order contains stations avoids, balance⟩⟩

/-- With a highest final run, stack-compatible coordinates need only
balance the constrained segments away from the free endpoint. -/
theorem exists_diagram_of_stack_coordinates_away_from_finish
    {layout : TunnelWallOrder first word.get}
    {x : WordPoint word → Nat} {height : RunIndex word → Nat} (order : WordDrawingOrder x height)
    (injectiveHeight : Function.Injective height)
    (contains : RespectsTunnelNesting layout x height)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (sameSide : ∀ j k : Fin word.length, (word.get j).switchWalls = true → (word.get k).switchWalls = true →
      x (markerPoint j) = x (markerPoint k) → j.val % 2 = k.val % 2)
    (avoids : AvoidsIntermediateTunnels layout x)
    {past : List Run} {last : Run} (drawing : drawWord x height = past ++ [last])
    (highest : ∀ s ∈ past, s.height ≤ last.height)
    (balanced : BalancedAwayFromFinish past last) :
    ∃ runs : List Run, RayDiagram.word runs = word ∧ check runs = true := by
  have simple : simpleCenterline (drawWord x height) = true :=
    (simpleCenterline_drawWord_iff_of_order order injectiveHeight stations).mpr
      (connectorsClear_drawWord_of_stack order contains stations avoids)
  have matched := matchingRays_drawWord_of_stack order injectiveHeight contains stations sameSide
  refine ⟨repairFinish past last, ?_, check_repairFinish (drawing ▸ simple) (drawing ▸ matched) highest balanced⟩
  rw [word_repairFinish, ← drawing, word_drawWord_of_order order]

private def nwWord : List Junction := [.north, .west]

private def nwRank : Ranking 3 := fun (row, col) =>
  if row = 0 then ([2, 3, 0] : List (Fin 6)).get col
  else ([1, 4, 5] : List (Fin 6)).get col

private def nwLayout : TunnelWallOrder false nwWord.get :=
  TunnelWallOrder.ofStack ((checkStack_iff (Assignment.fromJunctions false nwWord.get) nwRank).mp (by decide))

private def nwX (p : WordPoint nwWord) : Nat := ([0, 2, 3, 1] : List Nat).get p

private def nwHeight (r : RunIndex nwWord) : Nat := r.val

/-- Coordinate compatibility alone does not imply visible balance.
In the drawing of NW below, the upper run covers the lower N marker. -/
theorem compatible_coordinates_can_be_unbalanced :
    ∃ (w : List Junction) (layout : TunnelWallOrder false w.get)
      (x : WordPoint w → Nat) (height : RunIndex w → Nat),
      WordDrawingOrder x height ∧ RespectsTunnelNesting layout x height ∧
      AvoidsIntermediateTunnels layout x ∧ simpleCenterline (drawWord x height) = true ∧
      matchingRays (drawWord x height) = true ∧ balancedSegments (drawWord x height) = false := by
  have order : WordDrawingOrder nwX nwHeight := ⟨by decide, by decide, by decide⟩
  have contains : RespectsTunnelNesting nwLayout nwX nwHeight := by
    unfold RespectsTunnelNesting GapOverlap InsideTunnel
    decide
  have avoids : AvoidsIntermediateTunnels nwLayout nwX := by
    unfold AvoidsIntermediateTunnels TunnelWallOrder.BetweenTunnels InsideTunnel InGap
    decide
  have stations {s t : WordPoint nwWord} (_ : IsStation nwWord s) (eq : nwX s = nwX t) : s = t := by
    have injective : ∀ a b : WordPoint nwWord, nwX a = nwX b → a = b := by decide
    exact injective s t eq
  have sameSide : ∀ j k : Fin nwWord.length,
      (nwWord.get j).switchWalls = true → (nwWord.get k).switchWalls = true →
      nwX (markerPoint j) = nwX (markerPoint k) → j.val % 2 = k.val % 2 := by decide
  have injectiveHeight : Function.Injective nwHeight := fun _ _ eq => Fin.ext eq
  have clear := connectorsClear_drawWord_of_stack order contains stations avoids
  exact ⟨nwWord, nwLayout, nwX, nwHeight, order, contains, avoids,
    (simpleCenterline_drawWord_iff_of_order order injectiveHeight stations).mpr clear,
    matchingRays_drawWord_of_stack order injectiveHeight contains stations sameSide,
    by decide⟩

/-- Extending the highest run repairs the unbalanced NW drawing. -/
theorem repair_nw :
    ∃ past : List Run, ∃ last : Run,
      drawWord nwX nwHeight = past ++ [last] ∧
      check (past ++ [last]) = false ∧
      check (repairFinish past last) = true ∧
      RayDiagram.word (repairFinish past last) = nwWord := by
  exact ⟨[⟨0, 3, 0, [(2, .north)]⟩], ⟨3, 1, 1, []⟩, by decide, by decide, by decide, by decide⟩

private def swsesWord : List Junction := [.south, .west, .south, .east, .south]

private def swsesRank : Ranking 6 := fun (row, col) =>
  if row = 0 then ([10, 1, 0, 11, 8, 3] : List (Fin 12)).get col
  else ([9, 2, 5, 6, 7, 4] : List (Fin 12)).get col

private def swsesLayout : TunnelWallOrder false swsesWord.get :=
  TunnelWallOrder.ofStack ((checkStack_iff (Assignment.fromJunctions false swsesWord.get) swsesRank).mp (by decide))

/-- A valid stack for SWSES admits no drawing in which every overlapping
pair of segments is nested in that stack. The two lower runs are forced
to overlap at the upper south marker, with disjoint tunnel intervals. -/
theorem swses_stack_without_nested_coordinates :
    let w : List Junction := [.south, .west, .south, .east, .south]
    ∃ layout : TunnelWallOrder false w.get, ∀ (x : WordPoint w → Nat) (height : RunIndex w → Nat),
      WordDrawingOrder x height → Function.Injective height → ¬ RespectsTunnelNesting layout x height := by
  change ∃ layout : TunnelWallOrder false swsesWord.get, _
  refine ⟨swsesLayout, ?_⟩
  intro x height order distinct nested
  have noOverlap (a b : Fin (swsesWord.length + 1))
      (lower : height (gapRun swsesWord a) < height (gapRun swsesWord b))
      (outside : ¬ InsideTunnel (wallInterval swsesLayout.wallRank a) (wallInterval swsesLayout.wallRank b)) :
      ¬ GapOverlap x a b := fun overlap => outside (nested a b lower overlap)
  have west : height 0 < height 1 := order.west 1 rfl
  have east : height 2 < height 1 := order.east 3 rfl
  have g0 : x 0 < x 1 := order.gaps 0
  have g1 : x 1 < x 2 := order.gaps 1
  have g2 : x 3 < x 2 := order.gaps 2
  have g3 : x 4 < x 3 := order.gaps 3
  have g4 : x 4 < x 5 := order.gaps 4
  have g5 : x 5 < x 6 := order.gaps 5
  have left := noOverlap 0 2 west (by unfold InsideTunnel; decide)
  have before := noOverlap 4 2 east (by unfold InsideTunnel; decide)
  have after := noOverlap 5 3 east (by unfold InsideTunnel; decide)
  change ¬ (x 0 < x 2 ∧ x 3 < x 1) at left
  change ¬ (x 4 < x 2 ∧ x 3 < x 5) at before
  change ¬ (x 5 < x 3 ∧ x 4 < x 6) at after
  have overlap : GapOverlap x 1 5 := by
    change x 1 < x 6 ∧ x 5 < x 2
    omega
  have ne : height 0 ≠ height 2 := fun eq => (by decide : (0 : RunIndex swsesWord) ≠ 2) (distinct eq)
  rcases lt_or_gt_of_ne ne with lower | higher
  · exact noOverlap 1 5 lower (by unfold InsideTunnel; decide) overlap
  · exact noOverlap 5 1 higher (by unfold InsideTunnel; decide) ⟨overlap.2, overlap.1⟩

private def swsesCompatibleRank : Ranking 6 := fun (row, col) =>
  if row = 0 then ([10, 1, 0, 11, 9, 2] : List (Fin 12)).get col
  else ([7, 4, 5, 6, 8, 3] : List (Fin 12)).get col

/-- Another stack for SWSES is compatible with a valid drawing. -/
theorem swses_compatible_coordinates :
    let w : List Junction := [.south, .west, .south, .east, .south]
    ∃ (layout : TunnelWallOrder false w.get) (x : WordPoint w → Nat) (height : RunIndex w → Nat),
      WordDrawingOrder x height ∧ Function.Injective height ∧ RespectsTunnelNesting layout x height ∧
      AvoidsIntermediateTunnels layout x ∧ check (drawWord x height) = true := by
  change ∃ (layout : TunnelWallOrder false swsesWord.get) (x : WordPoint swsesWord → Nat)
    (height : RunIndex swsesWord → Nat), _
  let layout := TunnelWallOrder.ofStack ((checkStack_iff
    (Assignment.fromJunctions false swsesWord.get) swsesCompatibleRank).mp (by decide))
  let x (p : WordPoint swsesWord) := ([1, 2, 3, 2, 0, 2, 4] : List Nat).get p
  let height (r : RunIndex swsesWord) := ([1, 2, 0] : List Nat).get r
  refine ⟨layout, x, height, ⟨by decide, by decide, by decide⟩, ?_, ?_, ?_, by decide⟩
  · have injective : ∀ a b : Fin 3, height a = height b → a = b := by decide
    intro a b eq
    exact injective a b eq
  · unfold RespectsTunnelNesting GapOverlap InsideTunnel
    decide
  · unfold AvoidsIntermediateTunnels TunnelWallOrder.BetweenTunnels InsideTunnel InGap
    decide

/-- The word of the incompatible stack still has a valid ray diagram. -/
theorem swses_diagram :
    ∃ runs : List Run, RayDiagram.word runs = [.south, .west, .south, .east, .south] ∧ check runs = true := by
  obtain ⟨_, x, height, order, _, _, _, valid⟩ := swses_compatible_coordinates
  exact ⟨drawWord x height, word_drawWord_of_order order, valid⟩

end RayDiagram
end MapFolding
