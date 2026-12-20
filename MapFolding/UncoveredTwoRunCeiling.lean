import MapFolding.CoveredRunCeiling
import MapFolding.InternalRayColumns
import MapFolding.TurnPortExposure

/-! An uncovered ceiling can straddle a cut separating two lower ray
runs. Their orders can be placed in disjoint layer blocks and the
ceiling inserted around both. -/

namespace MapFolding.ComponentAssembly

open GluingCandidate RayDiagram RayDiagram.Segment RayFaceAccounting
  StackAssembly TunnelInsertion TunnelWallOrder

variable {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
variable {first : Bool} (blocks : Blocks first x) {i : Fin (blocks.boundaries + 1)}

/-- An uncovered highest gap is the only gap crossing some cut of the
drawing. The cut lies between abscissas `c` and `c + 1`. -/
theorem Blocks.exists_cut_crossed_only_by_uncovered_ceiling
    (order : WordDrawingOrder x height) {g : Gap word}
    (gm : g ∈ blocks.columns i) (uncovered : ¬ GapCovered x height g)
    (high : ∀ p ∈ blocks.columns i, p ≠ g → height (gapRun word p) < height (gapRun word g)) :
    ∃ c : Nat, x (gapLeft word g) ≤ c ∧ c < x (gapRight word g) ∧
      ∀ p : Gap word, p ≠ g → x (gapRight word p) ≤ c ∨ c < x (gapLeft word p) := by
  obtain ⟨s, lo, hi, lower⟩ := exists_lower_cut_of_not_covered order uncovered
  refine ⟨x s, lo, hi, fun p ne => ?_⟩
  by_contra! through
  have overlap : GapOverlap x g p := ⟨lo.trans_lt through.1, through.2.trans_lt hi⟩
  have pm := blocks.mem_columns.mpr ((blocks.mem_columns.mp gm).trans (blocks.overlaps overlap))
  exact (lower p (high p pm ne)).elim through.1.not_ge through.2.not_gt

/-- The lower columns occupy one ray run on each side of a cut through
the highest gap. -/
structure Blocks.UncoveredTwoRunCeiling (i : Fin (blocks.boundaries + 1))
    (height : RunIndex word → Nat) (g : Gap word) (startL nL startR nR : Nat) where
  left : RayRun word startL nL
  right : RayRun word startR nR
  columns : blocks.columns i = insert g (rayRunColumns word startL nL ∪ rayRunColumns word startR nR)
  cut : Nat
  inside : x (gapLeft word g) ≤ cut ∧ cut < x (gapRight word g)
  leftOf : ∀ p ∈ rayRunColumns word startL nL, x (gapRight word p) ≤ cut
  rightOf : ∀ p ∈ rayRunColumns word startR nR, cut < x (gapLeft word p)
  overlap : ∀ p ∈ rayRunColumns word startL nL ∪ rayRunColumns word startR nR, GapOverlap x p g
  lower : ∀ p ∈ rayRunColumns word startL nL ∪ rayRunColumns word startR nR,
    height (gapRun word p) < height (gapRun word g)

variable {blocks} {g : Gap word} {startL nL startR nR : Nat}

/-- Disjoint sets of columns can be assembled side by side if each
retained cut lies within one set. Exposure in each order survives. -/
theorem order_union_of_separate_cuts_left_first {left right : Finset (Gap word)}
    (a : PartialWallOrder first word.get left) (b : PartialWallOrder first word.get right)
    (apart : Disjoint left right)
    (separate : ∀ j, RetainedCut (left ∪ right) j → RetainedCut left j ∨ RetainedCut right j) :
    ∃ walls : PartialWallOrder first word.get (left ∪ right),
      SameComparisons left walls.coord a.coord ∧ SameComparisons right walls.coord b.coord ∧
      (∀ {p : Wall word.length} {side}, p.2 ∈ left → a.Exposed side p → walls.Exposed side p) ∧
      (∀ {p : Wall word.length} {side}, p.2 ∈ right → b.Exposed side p → walls.Exposed side p) ∧
      ∀ {p q : Wall word.length}, p.2 ∈ left → q.2 ∈ right → walls.coord p < walls.coord q := by
  classical
  let width := (Finset.univ.sup a.coord) + 1
  let coord (p : Wall word.length) :=
    if p.2 ∈ left then a.coord p else width + b.coord p
  have leftCoord {p : Wall word.length} (mem : p.2 ∈ left) : coord p = a.coord p := ite_eq_left mem
  have rightCoord {p : Wall word.length} (mem : p.2 ∈ right) : coord p = width + b.coord p :=
    ite_eq_right (fun both => Finset.disjoint_left.mp apart both mem)
  have lt {p q : Wall word.length} (pm : p.2 ∈ left) (qm : q.2 ∈ right) : coord p < coord q := by
    rw [leftCoord pm, rightCoord qm]
    exact (Nat.lt_succ_of_le (Finset.le_sup (f := a.coord) (Finset.mem_univ p))).trans_le (Nat.le_add_right ..)
  have leftComp : SameComparisons left coord a.coord := fun pm qm => by rw [leftCoord pm, leftCoord qm]
  have rightComp : SameComparisons right coord b.coord := fun pm qm => by rw [rightCoord pm, rightCoord qm, Nat.add_lt_add_iff_left]
  let l := a.reindex coord leftComp
  let r := b.reindex coord rightComp
  have noLink {j k : Fin word.length} (jm : RetainedCut left j) (km : RetainedCut right k)
      (u v : Bool) : ¬ linkCrosses coord (link word.get j u) (link word.get k v) := by
    have ac := lt (p := (link word.get j u).1) (q := (link word.get k v).1) jm.1 km.1
    have ad := lt (p := (link word.get j u).1) (q := (link word.get k v).2) jm.1 km.2
    have bc := lt (p := (link word.get j u).2) (q := (link word.get k v).1) jm.2 km.1
    have bd := lt (p := (link word.get j u).2) (q := (link word.get k v).2) jm.2 km.2
    unfold linkCrosses Alternates
    omega
  let walls : PartialWallOrder first word.get (left ∪ right) := {
    coord
    distinct := by
      intro p pm q qm eq
      rcases Finset.mem_union.mp pm with pm | pm <;> rcases Finset.mem_union.mp qm with qm | qm
      · exact l.distinct pm qm eq
      · exact ((lt pm qm).ne eq).elim
      · exact ((lt qm pm).ne eq.symm).elim
      · exact r.distinct pm qm eq
    ordered := fun p pm => (Finset.mem_union.mp pm).elim (l.ordered p) (r.ordered p)
    laminar := by
      intro p q pm qm ne
      rcases Finset.mem_union.mp pm with pm | pm <;> rcases Finset.mem_union.mp qm with qm | qm
      · exact l.laminar pm qm ne
      · exact Or.inl (lt (p := (true, p)) (q := (false, q)) pm qm)
      · exact Or.inr (Or.inl (lt (p := (true, q)) (q := (false, p)) qm pm))
      · exact r.laminar pm qm ne
    step := fun j mem => (separate j mem).elim (l.step j) (r.step j)
    links := by
      intro j k jm km ne parity u v
      rcases separate j jm with jm | jm <;> rcases separate k km with km | km
      · exact l.links j k jm km ne parity u v
      · exact noLink jm km u v
      · exact fun cross => noLink km jm v u (Or.symm cross)
      · exact r.links j k jm km ne parity u v
  }
  refine ⟨walls, leftComp, rightComp, ?_, ?_, fun {_ _} => lt⟩
  · intro p side pm free k kept parity v
    rcases separate k kept with kl | kr
    · exact (SameComparisons.exposed_iff (f := l) (h := a) leftComp pm side).mpr free k kl parity v
    · have first := lt (p := p) (q := (link word.get k v).1) pm kr.1
      have second := lt (p := p) (q := (link word.get k v).2) pm kr.2
      change ¬ BetweenWalls (coord (link word.get k v).1) (coord (link word.get k v).2) (coord p)
      unfold BetweenWalls
      omega
  · intro p side pm free k kept parity v
    rcases separate k kept with kl | kr
    · have first := lt (p := (link word.get k v).1) (q := p) kl.1 pm
      have second := lt (p := (link word.get k v).2) (q := p) kl.2 pm
      change ¬ BetweenWalls (coord (link word.get k v).1) (coord (link word.get k v).2) (coord p)
      unfold BetweenWalls
      omega
    · exact (SameComparisons.exposed_iff (f := r) (h := b) rightComp pm side).mpr free k kr parity v

/-- Assemble two disjoint orders while preserving their comparisons
and exposure. -/
theorem order_union_of_separate_cuts {left right : Finset (Gap word)}
    (a : PartialWallOrder first word.get left) (b : PartialWallOrder first word.get right)
    (apart : Disjoint left right)
    (separate : ∀ j, RetainedCut (left ∪ right) j → RetainedCut left j ∨ RetainedCut right j) :
    ∃ walls : PartialWallOrder first word.get (left ∪ right),
      SameComparisons left walls.coord a.coord ∧ SameComparisons right walls.coord b.coord ∧
      (∀ {p : Wall word.length} {side}, p.2 ∈ left → a.Exposed side p → walls.Exposed side p) ∧
      (∀ {p : Wall word.length} {side}, p.2 ∈ right → b.Exposed side p → walls.Exposed side p) := by
  obtain ⟨walls, leftCmp, rightCmp, leftFree, rightFree, _⟩ :=
    order_union_of_separate_cuts_left_first a b apart separate
  exact ⟨walls, leftCmp, rightCmp, leftFree, rightFree⟩

/-- Either side may be placed below the other in the union. -/
theorem order_union_of_separate_cuts_in_direction {left right : Finset (Gap word)}
    (a : PartialWallOrder first word.get left) (b : PartialWallOrder first word.get right)
    (apart : Disjoint left right)
    (separate : ∀ j, RetainedCut (left ∪ right) j → RetainedCut left j ∨ RetainedCut right j)
    (leftFirst : Bool) :
    ∃ walls : PartialWallOrder first word.get (left ∪ right),
      SameComparisons left walls.coord a.coord ∧ SameComparisons right walls.coord b.coord ∧
      (∀ {p : Wall word.length} {side}, p.2 ∈ left → a.Exposed side p → walls.Exposed side p) ∧
      (∀ {p : Wall word.length} {side}, p.2 ∈ right → b.Exposed side p → walls.Exposed side p) ∧
      ∀ {p q : Wall word.length}, p.2 ∈ left → q.2 ∈ right →
        if leftFirst then walls.coord p < walls.coord q else walls.coord q < walls.coord p := by
  cases leftFirst
  · have same := Finset.union_comm right left
    let otherFirst : ∀ j, RetainedCut (right ∪ left) j → RetainedCut right j ∨ RetainedCut left j :=
      fun j h => (separate j (same ▸ h)).symm
    obtain ⟨walls, rightCmp, leftCmp, rightFree, leftFree, compare⟩ :=
      order_union_of_separate_cuts_left_first b a apart.symm otherFirst
    let result : PartialWallOrder first word.get (left ∪ right) := same ▸ walls
    have castOrder {s t : Finset (Gap word)} (eq : s = t) (order : PartialWallOrder first word.get s) :
        (eq ▸ order : PartialWallOrder first word.get t).coord = order.coord ∧
          ∀ side p, (eq ▸ order : PartialWallOrder first word.get t).Exposed side p ↔
            order.Exposed side p := by
      subst t
      exact ⟨rfl, fun _ _ => Iff.rfl⟩
    have ⟨coord, exposed⟩ := castOrder same walls
    change result.coord = walls.coord at coord
    exact ⟨result, by rw [coord]; exact leftCmp, by rw [coord]; exact rightCmp,
      fun {_ side} pm hp => (exposed side _).mpr (leftFree pm hp),
      fun {_ side} pm hp => (exposed side _).mpr (rightFree pm hp),
      fun {_ _} pm qm => by simpa only [Bool.false_eq_true, ↓reduceIte, coord] using compare qm pm⟩
  · exact order_union_of_separate_cuts_left_first a b apart separate

namespace Blocks.UncoveredTwoRunCeiling

variable (shape : blocks.UncoveredTwoRunCeiling i height g startL nL startR nR)

include shape in
private theorem leftRight_disjoint (order : WordDrawingOrder x height) :
    Disjoint (rayRunColumns word startL nL) (rayRunColumns word startR nR) := by
  rw [Finset.disjoint_left]
  intro p lm rm
  exact (lt_irrefl _) ((shape.rightOf p rm).trans ((order.gaps p).trans_le (shape.leftOf p lm)))

private theorem endpoint_bounds (order : WordDrawingOrder x height) {p : Gap word} {s : WordPoint word}
    (endpoint : s = p.castSucc ∨ s = p.succ) :
    x (gapLeft word p) ≤ x s ∧ x s ≤ x (gapRight word p) := by
  have wide := order.gaps p
  rcases endpoint with rfl | rfl <;> cases dir : goingRight word p.val <;>
    simp only [gapLeft, gapRight, dir, Bool.false_eq_true, ↓reduceIte] at wide ⊢ <;> omega

include shape in
private theorem retained_lower (order : WordDrawingOrder x height) (j : Fin word.length) :
    RetainedCut (rayRunColumns word startL nL ∪ rayRunColumns word startR nR) j →
      RetainedCut (rayRunColumns word startL nL) j ∨ RetainedCut (rayRunColumns word startR nR) j := by
  intro kept
  have before := endpoint_bounds order (p := j.castSucc) (s := markerPoint j) (Or.inr rfl)
  have after := endpoint_bounds order (p := j.succ) (s := markerPoint j) (Or.inl rfl)
  rcases Finset.mem_union.mp kept.1 with a | a <;> rcases Finset.mem_union.mp kept.2 with b | b
  · exact Or.inl ⟨a, b⟩
  · exact ((lt_irrefl _) ((shape.rightOf _ b).trans_le (after.1.trans (before.2.trans (shape.leftOf _ a))))).elim
  · exact ((lt_irrefl _) ((shape.rightOf _ a).trans_le (before.1.trans (after.2.trans (shape.leftOf _ b))))).elim
  · exact Or.inr ⟨a, b⟩

private theorem incident_lower_at_inner_point (order : WordDrawingOrder x height)
    {p : Gap word} {s : WordPoint word} (inside : InGap x s g)
    (endpoint : s = p.castSucc ∨ s = p.succ) :
    (x s ≤ shape.cut → p ∈ rayRunColumns word startL nL) ∧
      (shape.cut < x s → p ∈ rayRunColumns word startR nR) := by
  have overlap := gap_overlap_at_end inside (order.gaps p) endpoint
  have gm : g ∈ blocks.columns i := shape.columns.symm ▸ Finset.mem_insert_self _ _
  have pm := blocks.mem_columns.mpr ((blocks.mem_columns.mp gm).trans (blocks.overlaps overlap))
  have different : p ≠ g := by
    intro eq
    subst p
    rcases endpoint with rfl | rfl <;> cases dir : goingRight word g.val <;>
      simp [InGap, gapLeft, gapRight, dir] at inside
  have lower := (Finset.mem_insert.mp (shape.columns ▸ pm)).resolve_left different
  obtain ⟨boundL, boundR⟩ := endpoint_bounds order endpoint
  exact ⟨fun h => (Finset.mem_union.mp lower).resolve_right
    (fun hr => ((shape.rightOf p hr).trans_le boundL).not_ge h),
    fun h => (Finset.mem_union.mp lower).resolve_left
      (fun hl => ((boundR.trans (shape.leftOf p hl)).not_gt h))⟩

private theorem terminal_start {start n : Nat} (run : RayRun word start n)
    (noEarlier : ∀ p : Gap word, (run.gap 0).castSucc = p.succ → p ∈ rayRunColumns word start n) :
    start = 0 := by
  by_contra nonzero
  let p : Gap word := ⟨start - 1, by have := run.bound; omega⟩
  have endpt : (run.gap 0).castSucc = p.succ := Fin.ext (by change start + 0 = (start - 1) + 1; omega)
  have impossible := (mem_rayRunColumns.mp (noEarlier p endpt)).1
  change start ≤ start - 1 at impossible
  omega

private theorem terminal_finish {start n : Nat} (run : RayRun word start n)
    (noLater : ∀ p : Gap word, (run.gap (Fin.last n)).succ = p.castSucc → p ∈ rayRunColumns word start n) :
    start + n = word.length := by
  by_contra notLast
  let p : Gap word := ⟨start + n + 1, by have := run.bound; omega⟩
  have endpt : (run.gap (Fin.last n)).succ = p.castSucc := rfl
  have impossible := (mem_rayRunColumns.mp (noLater p endpt)).2
  change start + n + 1 ≤ start + n at impossible
  omega

private theorem run_ends_same_direction {start n : Nat} (run : RayRun word start n) :
    goingRight word (run.gap (Fin.last n)).val = goingRight word (run.gap 0).val :=
  congrArg (fun k : RunIndex word => k.val % 2 == 0) (run.sameRun (run.gap_mem _) (run.gap_mem _))

include shape in
private theorem left_terminal (order : WordDrawingOrder x height) :
    startL = 0 ∨ startL + nL = word.length := by
  have process {p : Gap word} (pm : p ∈ rayRunColumns word startL nL) :
      ∀ r : Gap word, (gapRight word p = r.castSucc ∨ gapRight word p = r.succ) →
        r ∈ rayRunColumns word startL nL :=
    fun _ endpt => (shape.incident_lower_at_inner_point order
      ⟨(shape.overlap _ (Finset.mem_union_left _ pm)).2, (shape.leftOf _ pm).trans_lt shape.inside.2⟩
      endpt).1 (shape.leftOf _ pm)
  cases dir : goingRight word (shape.left.gap 0).val
  · apply Or.inl (terminal_start shape.left (fun p endpt => ?_))
    exact process (shape.left.gap_mem 0) p (Or.inr (by simpa only [gapRight, dir, Bool.false_eq_true, ↓reduceIte] using endpt))
  · have lastDir := (run_ends_same_direction shape.left).trans dir
    apply Or.inr (terminal_finish shape.left (fun p endpt => ?_))
    exact process (shape.left.gap_mem (Fin.last nL)) p (Or.inl (by simpa only [gapRight, lastDir, ↓reduceIte] using endpt))

include shape in
private theorem right_terminal (order : WordDrawingOrder x height) :
    startR = 0 ∨ startR + nR = word.length := by
  have process {p : Gap word} (pm : p ∈ rayRunColumns word startR nR) :
      ∀ r : Gap word, (gapLeft word p = r.castSucc ∨ gapLeft word p = r.succ) →
        r ∈ rayRunColumns word startR nR :=
    fun _ endpt => (shape.incident_lower_at_inner_point order
      ⟨shape.inside.1.trans_lt (shape.rightOf _ pm), (shape.overlap _ (Finset.mem_union_right _ pm)).1⟩
      endpt).2 (shape.rightOf _ pm)
  cases dir : goingRight word (shape.right.gap 0).val
  · have lastDir := (run_ends_same_direction shape.right).trans dir
    apply Or.inr (terminal_finish shape.right (fun p endpt => ?_))
    exact process (shape.right.gap_mem (Fin.last nR)) p
      (Or.inl (by simpa only [gapLeft, lastDir, Bool.false_eq_true, ↓reduceIte] using endpt))
  · apply Or.inl (terminal_start shape.right (fun p endpt => ?_))
    exact process (shape.right.gap_mem 0) p (Or.inr (by simpa only [gapLeft, dir, ↓reduceIte] using endpt))

include shape in
private theorem absent : g ∉ rayRunColumns word startL nL ∪ rayRunColumns word startR nR :=
  fun mem => (lt_irrefl _) (shape.lower g mem)

include shape in
private theorem ceiling_nonterminal (order : WordDrawingOrder x height) :
    g ≠ 0 ∧ g ≠ Fin.last word.length := by
  have left := shape.left_terminal order
  have right := shape.right_terminal order
  have leftStart (h : startL = 0) : (0 : Gap word) ∈ rayRunColumns word startL nL :=
    mem_rayRunColumns.mpr (by simp [h])
  have rightStart (h : startR = 0) : (0 : Gap word) ∈ rayRunColumns word startR nR :=
    mem_rayRunColumns.mpr (by simp [h])
  have leftFinish (h : startL + nL = word.length) : Fin.last word.length ∈ rayRunColumns word startL nL :=
    mem_rayRunColumns.mpr ⟨h ▸ Nat.le_add_right .., h.ge⟩
  have rightFinish (h : startR + nR = word.length) : Fin.last word.length ∈ rayRunColumns word startR nR :=
    mem_rayRunColumns.mpr ⟨h ▸ Nat.le_add_right .., h.ge⟩
  have disj := Finset.disjoint_left.mp (shape.leftRight_disjoint order)
  have member (p : Gap word) (pm : p ∈ rayRunColumns word startL nL ∪ rayRunColumns word startR nR) :
      g ≠ p := fun eq => shape.absent (eq.symm ▸ pm)
  rcases left with l | l <;> rcases right with r | r
  · exact (disj (leftStart l) (rightStart r)).elim
  · exact ⟨member _ (Finset.mem_union_left _ (leftStart l)), member _ (Finset.mem_union_right _ (rightFinish r))⟩
  · exact ⟨member _ (Finset.mem_union_right _ (rightStart r)), member _ (Finset.mem_union_left _ (leftFinish l))⟩
  · exact (disj (leftFinish l) (rightFinish r)).elim

private theorem cut_at_endpoint {p : Gap word} (first : p ≠ 0) (last : p ≠ Fin.last word.length)
    {s : WordPoint word} (endpt : s = p.castSucc ∨ s = p.succ) :
    ∃ k : Fin word.length, GapIncident p k ∧ markerPoint k = s := by
  rcases endpt with rfl | rfl
  · have nonzero : 0 < p.val := Nat.pos_of_ne_zero (fun eq => first (Fin.ext eq))
    let j : Fin word.length := ⟨p.val - 1, by have := p.isLt; omega⟩
    have same : j.succ = p := Fin.ext (by change p.val - 1 + 1 = p.val; omega)
    exact ⟨j, Or.inr same.symm, Fin.ext (show j.val + 1 = p.val from congrArg Fin.val same)⟩
  · have bound : p.val < word.length :=
      lt_of_le_of_ne (Nat.le_of_lt_succ p.isLt) (fun eq => last (Fin.ext eq))
    exact ⟨⟨p.val, bound⟩, Or.inl rfl, rfl⟩

private def enteringColumn (word : List Junction) (j : Fin word.length) (fromLeft : Bool) : Gap word :=
  if fromLeft then rightTunnelColumn word j else leftTunnelColumn word j

private def approachedEnd (word : List Junction) (g : Gap word) (fromLeft : Bool) : WordPoint word :=
  if fromLeft then gapLeft word g else gapRight word g

private theorem enteringColumn_incident (j : Fin word.length) (fromLeft : Bool) :
    GapIncident (enteringColumn word j fromLeft) j := by
  cases fromLeft <;> cases dir : goingRight word j.val <;>
    simp [enteringColumn, GapIncident, leftTunnelColumn, rightTunnelColumn, dir]

include shape in
private theorem exterior_on_side {j : Fin word.length} (cross : blocks.index j.castSucc ≠ blocks.index j.succ)
    (fromLeft : Bool) (assigned : blocks.index (enteringColumn word j fromLeft) = i) :
    if fromLeft then x (markerPoint j) ≤ x (gapLeft word g)
      else x (gapRight word g) ≤ x (markerPoint j) := by
  have gm : g ∈ blocks.columns i := shape.columns.symm ▸ Finset.mem_insert_self _ _
  obtain ⟨ray, _, k, left, right, _⟩ := blocks.atBoundary j cross
  obtain ⟨leftEnd, rightEnd⟩ := adjacent_ray_gaps j ray
  cases fromLeft
  · change blocks.index (leftTunnelColumn word j) = i at assigned
    have hi : blocks.index g < blocks.index (rightTunnelColumn word j) := by
      rw [← (blocks.mem_columns.mp gm), ← assigned, left, right]
      exact Nat.lt_succ_self _
    simpa only [rightEnd, Bool.false_eq_true, ↓reduceIte] using blocks.geometricOrder hi
  · change blocks.index (rightTunnelColumn word j) = i at assigned
    have lo : blocks.index (leftTunnelColumn word j) < blocks.index g := by
      rw [← (blocks.mem_columns.mp gm), ← assigned, left, right]
      exact Nat.lt_succ_self _
    simpa only [leftEnd, ↓reduceIte] using blocks.geometricOrder lo

include shape in
private theorem lower_membership_of_incident {j : Fin word.length} {p : Gap word}
    (order : WordDrawingOrder x height)
    (mem : p ∈ rayRunColumns word startL nL ∪ rayRunColumns word startR nR)
    (atPort : GapIncident p j) :
    (x (markerPoint j) ≤ shape.cut → p ∈ rayRunColumns word startL nL) ∧
      (shape.cut < x (markerPoint j) → p ∈ rayRunColumns word startR nR) := by
  have ends : markerPoint j = p.castSucc ∨ markerPoint j = p.succ := by
    rcases atPort with rfl | rfl
    · exact Or.inr rfl
    · exact Or.inl rfl
  obtain ⟨lo, hi⟩ := endpoint_bounds order ends
  exact ⟨fun h => (Finset.mem_union.mp mem).resolve_right
    (fun hr => ((shape.rightOf p hr).trans_le lo).not_ge h),
    fun h => (Finset.mem_union.mp mem).resolve_left
      (fun hl => ((hi.trans (shape.leftOf p hl)).not_gt h))⟩

private theorem ray_ports_of_incident {j : Fin word.length} {p : Gap word}
    (incident : GapIncident p j) : p = leftTunnelColumn word j ∨ p = rightTunnelColumn word j := by
  cases dir : goingRight word j.val <;>
    simpa [GapIncident, leftTunnelColumn, rightTunnelColumn, dir, or_comm] using incident

include shape in
private theorem exterior_lies_at_ceiling_end (order : WordDrawingOrder x height)
    {j : Fin word.length} (cross : blocks.index j.castSucc ≠ blocks.index j.succ)
    (fromLeft : Bool) (assigned : blocks.index (enteringColumn word j fromLeft) = i) :
    x (markerPoint j) = x (approachedEnd word g fromLeft) := by
  let p := enteringColumn word j fromLeft
  have rayJ := (blocks.atBoundary j cross).1
  have endAtJ : x (approachedEnd word p fromLeft) = x (markerPoint j) := by
    change x (approachedEnd word (enteringColumn word j fromLeft) fromLeft) = _
    cases fromLeft
    · exact congrArg x (adjacent_ray_gaps j rayJ).1
    · exact congrArg x (adjacent_ray_gaps j rayJ).2
  by_cases pg : p = g
  · exact (pg ▸ endAtJ).symm
  have lowerMem : p ∈ rayRunColumns word startL nL ∪ rayRunColumns word startR nR :=
    (Finset.mem_insert.mp (shape.columns ▸ blocks.mem_columns.mpr assigned.symm)).resolve_left pg
  have endPt : approachedEnd word g fromLeft = g.castSucc ∨ approachedEnd word g fromLeft = g.succ := by
    cases fromLeft <;> cases dir : goingRight word g.val <;>
      simp [approachedEnd, gapLeft, gapRight, dir]
  obtain ⟨first, last⟩ := shape.ceiling_nonterminal order
  obtain ⟨k, atG, endK⟩ := cut_at_endpoint first last endPt
  have gm : g ∈ blocks.columns i := shape.columns.symm ▸ Finset.mem_insert_self _ _
  have ne : k.castSucc ≠ k.succ := fun eq =>
    (Nat.ne_of_lt (Nat.lt_succ_self k.val)) (congrArg Fin.val eq)
  have kCross : blocks.index k.castSucc ≠ blocks.index k.succ := by
    intro same
    have inc : IncidentCut (rayRunColumns word startL nL ∪ rayRunColumns word startR nR) g k := by
      rcases atG with eq | eq
      · have hm := blocks.mem_columns.mpr ((blocks.mem_columns.mp gm).trans ((congrArg blocks.index eq).trans same))
        exact Or.inl ⟨eq.symm, (Finset.mem_insert.mp (shape.columns ▸ hm)).resolve_left
          (fun h => ne (eq.symm.trans h.symm))⟩
      · have hm := blocks.mem_columns.mpr ((blocks.mem_columns.mp gm).trans ((congrArg blocks.index eq).trans same.symm))
        exact Or.inr ⟨eq.symm, (Finset.mem_insert.mp (shape.columns ▸ hm)).resolve_left
          (fun h => ne (h.trans eq))⟩
    let q := portColumn g k
    have qm : q ∈ rayRunColumns word startL nL ∪ rayRunColumns word startR nR := TunnelInsertion.port_mem inc
    have qIncident : GapIncident q k := by
      unfold q portColumn
      split <;> first | exact Or.inl rfl | exact Or.inr rfl
    have pIncident : GapIncident p j := enteringColumn_incident _ _
    have pSide := shape.lower_membership_of_incident order lowerMem pIncident
    have qSide := shape.lower_membership_of_incident order qm qIncident
    have jOut : ¬ RetainedCut (rayRunColumns word startL nL ∪ rayRunColumns word startR nR) j := by
      intro kept
      have a := blocks.mem_columns.mp (shape.columns.symm ▸ Finset.mem_insert_of_mem kept.1)
      have b := blocks.mem_columns.mp (shape.columns.symm ▸ Finset.mem_insert_of_mem kept.2)
      exact cross (a.symm.trans b)
    have kOut : ¬ RetainedCut (rayRunColumns word startL nL ∪ rayRunColumns word startR nR) k := by
      intro kept
      exact shape.absent (atG.elim (fun eq => eq.symm ▸ kept.1) (fun eq => eq.symm ▸ kept.2))
    have jBound := shape.exterior_on_side cross fromLeft assigned
    have posK := congrArg x endK
    have equal : j = k := by
      cases fromLeft
      · change x (gapRight word g) ≤ x (markerPoint j) at jBound
        change x (markerPoint k) = x (gapRight word g) at posK
        exact shape.right.eq_of_leaving_cuts (shape.right_terminal order)
          (pSide.2 (shape.inside.2.trans_le jBound)) (qSide.2 (posK.symm ▸ shape.inside.2)) pIncident qIncident
          (fun h => jOut ⟨Finset.mem_union_right _ h.1, Finset.mem_union_right _ h.2⟩)
          (fun h => kOut ⟨Finset.mem_union_right _ h.1, Finset.mem_union_right _ h.2⟩)
      · change x (markerPoint j) ≤ x (gapLeft word g) at jBound
        change x (markerPoint k) = x (gapLeft word g) at posK
        exact shape.left.eq_of_leaving_cuts (shape.left_terminal order)
          (pSide.1 (jBound.trans shape.inside.1)) (qSide.1 (posK.symm ▸ shape.inside.1)) pIncident qIncident
          (fun h => jOut ⟨Finset.mem_union_left _ h.1, Finset.mem_union_left _ h.2⟩)
          (fun h => kOut ⟨Finset.mem_union_left _ h.1, Finset.mem_union_left _ h.2⟩)
    exact cross (equal.symm ▸ same)
  obtain ⟨rayK, _, b, kl, kr, _⟩ := blocks.atBoundary k kCross
  obtain ⟨_, _, a, jl, jr, _⟩ := blocks.atBoundary j cross
  obtain ⟨kLeft, kRight⟩ := adjacent_ray_gaps k rayK
  have gAtK : g = enteringColumn word k fromLeft := by
    have width := order.gaps g
    rcases ray_ports_of_incident atG with left | right <;> cases fromLeft
    · exact left
    · exact (width.ne (congrArg x (by
        simpa only [approachedEnd, ↓reduceIte, ← left] using endK.symm.trans kLeft.symm))).elim
    · exact (width.ne (congrArg x (by
        simpa only [approachedEnd, Bool.false_eq_true, ↓reduceIte, ← right] using kRight.trans endK))).elim
    · exact right
  have other : i = blocks.index (enteringColumn word k fromLeft) :=
    (blocks.mem_columns.mp gm).trans (congrArg blocks.index gAtK)
  have same : a = b := by
    cases fromLeft
    · change blocks.index (leftTunnelColumn word j) = i at assigned
      change i = blocks.index (leftTunnelColumn word k) at other
      exact Fin.castSucc_injective _ (jl.symm.trans (assigned.trans (other.trans kl)))
    · change blocks.index (rightTunnelColumn word j) = i at assigned
      change i = blocks.index (rightTunnelColumn word k) at other
      exact Fin.succ_injective _ (jr.symm.trans (assigned.trans (other.trans kr)))
  subst b
  exact (blocks.eq_marker_of_same_interface cross kCross (jl.trans kl.symm) (jr.trans kr.symm)).trans (congrArg x endK)

include shape in
private theorem turn_opposite_exterior (order : WordDrawingOrder x height)
    (injective : Function.Injective height)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true)
    {j k : Fin word.length} (cross : blocks.index j.castSucc ≠ blocks.index j.succ)
    {p : Gap word} (port : GapIncident p j) (pm : p ∈ blocks.columns i)
    (incident : IncidentCut (rayRunColumns word startL nL ∪ rayRunColumns word startR nR) g k) :
    k.val % 2 ≠ j.val % 2 := by
  have enclosing := enclosing_turns_of_lower_gaps order shape.absent (fun hp => shape.lower _ hp) k incident
  have turn : (word.get k).switchWalls = false := by split at enclosing <;> rw [enclosing] <;> rfl
  have different := abscissa_ray_ne_turn stations (blocks.atBoundary j cross).1 turn
  have kPort : GapIncident g k :=
    incident.elim (fun h => Or.inl h.1.symm) (fun h => Or.inr h.1.symm)
  have endK := marker_at_end_of_incident_gap (x := x) kPort
  obtain left | right := ray_ports_of_incident port
  · have assigned := (blocks.mem_columns.mp pm).symm
    rw [left] at assigned
    have atJ := shape.exterior_lies_at_ceiling_end order cross false assigned
    rcases endK with start | finish
    · exact Blocks.opposite_sides_of_spanning_gap order injective stations checked start.symm atJ.symm
    · exact (different (atJ.trans finish.symm)).elim
  · have assigned := (blocks.mem_columns.mp pm).symm
    rw [right] at assigned
    have atJ := shape.exterior_lies_at_ceiling_end order cross true assigned
    rcases endK with start | finish
    · exact (different (atJ.trans start.symm)).elim
    · exact (Blocks.opposite_sides_of_spanning_gap order injective stations checked atJ.symm finish.symm).symm

private theorem cast_coord {n : Nat} {first : Bool} {word : Fin n → Junction}
    {a b : Finset (Column n)} (eq : a = b) (old : PartialWallOrder first word a) :
    (eq ▸ old : PartialWallOrder first word b).coord = old.coord := by subst b; rfl

private theorem cast_exposed {n : Nat} {first : Bool} {word : Fin n → Junction}
    {a b : Finset (Column n)} (eq : a = b) (old : PartialWallOrder first word a)
    (side : Nat) (p : Wall n) :
    (eq ▸ old : PartialWallOrder first word b).Exposed side p ↔ old.Exposed side p := by subst b; rfl

include shape in
/-- Assemble a ceiling above two lower runs on opposite sides of an
empty cut. The assembly retains every exterior port. -/
theorem exists_local_wall_order (order : WordDrawingOrder x height)
    (injective : Function.Injective height)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true) :
    Nonempty (blocks.LocalWallOrder height i) := by
  obtain ⟨l, leftFree⟩ := shape.left.exists_order_of_terminal (first := first) (shape.left_terminal order)
  obtain ⟨r, rightFree⟩ := shape.right.exists_order_of_terminal (first := first) (shape.right_terminal order)
  obtain ⟨old, _, _, leftKeep, rightKeep⟩ := order_union_of_separate_cuts l r
    (shape.leftRight_disjoint order) (shape.retained_lower order)
  have free {j : Fin word.length} {p : Gap word}
      (pm : p ∈ rayRunColumns word startL nL ∪ rayRunColumns word startR nR) (port : GapIncident p j)
      (outside : ¬ RetainedCut (rayRunColumns word startL nL ∪ rayRunColumns word startR nR) j)
      (a : Bool) : old.Exposed (j.val % 2) (a, p) := by
    rcases Finset.mem_union.mp pm with lm | rm
    · exact leftKeep lm (leftFree lm port
        (fun h => outside ⟨Finset.mem_union_left _ h.1, Finset.mem_union_left _ h.2⟩) a)
    · exact rightKeep rm (rightFree rm port
        (fun h => outside ⟨Finset.mem_union_right _ h.1, Finset.mem_union_right _ h.2⟩) a)
  let ports : Set (Nat × Wall word.length) := {tag | ∃ j : Fin word.length,
    blocks.index j.castSucc ≠ blocks.index j.succ ∧ GapIncident tag.2.2 j ∧
      tag.2.2 ∈ blocks.columns i ∧ tag.1 = j.val % 2}
  have active {side p} (tag : (side, p) ∈ ports) :
      p.2 ∈ insert g (rayRunColumns word startL nL ∪ rayRunColumns word startR nR) := by
    obtain ⟨_, _, _, mem, _⟩ := tag
    exact shape.columns ▸ mem
  have insertable : OutermostExposure old g ports := by
    constructor
    · intro j inc a
      have port : GapIncident (portColumn g j) j := by unfold portColumn; split <;> first | exact Or.inl rfl | exact Or.inr rfl
      refine free (TunnelInsertion.port_mem inc) port ?_ a
      intro kept
      exact shape.absent (inc.elim (fun h => h.1 ▸ kept.1) (fun h => h.1 ▸ kept.2))
    · rintro side p ⟨j, cross, inc, inBlock, rfl⟩ mem
      refine ⟨free mem inc ?_ p.1, fun k incident same => ?_⟩
      · intro kept
        have left := blocks.mem_columns.mp (shape.columns.symm ▸ Finset.mem_insert_of_mem kept.1)
        have right := blocks.mem_columns.mp (shape.columns.symm ▸ Finset.mem_insert_of_mem kept.2)
        exact cross (left.symm.trans right)
      · exact (shape.turn_opposite_exterior order injective stations checked cross inc inBlock incident same).elim
  obtain ⟨extension, _, enclosed, exposed⟩ :=
    (outermost_extension_with_exposure_iff old shape.absent
      (enclosing_turns_of_lower_gaps order shape.absent (fun hp => shape.lower _ hp)) ports (fun {_ _} h => active h)).mpr insertable
  refine ⟨⟨shape.columns.symm ▸ extension, ?_, ?_⟩⟩
  · intro p q pm qm overlap below
    rw [cast_coord]
    rcases Finset.mem_insert.mp (shape.columns ▸ pm) with eq | pl <;>
      rcases Finset.mem_insert.mp (shape.columns ▸ qm) with eq' | ql
    · exact (below.ne (congrArg (height ∘ gapRun word) (eq.trans eq'.symm))).elim
    · exact (below.not_gt (eq.symm ▸ shape.lower _ ql)).elim
    · exact eq'.symm ▸ enclosed _ pl
    · rcases Finset.mem_union.mp pl with pl | pl <;> rcases Finset.mem_union.mp ql with ql | ql
      · exact (below.ne (congrArg height (shape.left.sameRun pl ql))).elim
      · exact ((shape.rightOf _ ql).not_ge (overlap.2.le.trans (shape.leftOf _ pl))).elim
      · exact ((shape.rightOf _ pl).not_ge (overlap.1.le.trans (shape.leftOf _ ql))).elim
      · exact (below.ne (congrArg height (shape.right.sameRun pl ql))).elim
  · intro j cross p port pm a
    exact (cast_exposed shape.columns.symm extension _ _).mpr
      (exposed (j.val % 2) (a, p) ⟨j, cross, port, pm, rfl⟩)

include shape in
/-- The uncovered two-run assembly exposes opposite folded sides at the
left and right exterior interfaces. -/
theorem opposite_interface_sides (order : WordDrawingOrder x height)
    (injective : Function.Injective height)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true)
    {j k : Fin word.length} (jCross : blocks.index j.castSucc ≠ blocks.index j.succ)
    (kCross : blocks.index k.castSucc ≠ blocks.index k.succ)
    (entry : blocks.index (rightTunnelColumn word j) = i)
    (exit : blocks.index (leftTunnelColumn word k) = i) : j.val % 2 ≠ k.val % 2 :=
  Blocks.opposite_sides_of_spanning_gap order injective stations checked
    (shape.exterior_lies_at_ceiling_end order jCross true entry).symm
    (shape.exterior_lies_at_ceiling_end order kCross false exit).symm

end Blocks.UncoveredTwoRunCeiling

private theorem ray_run_at_one_side (order : WordDrawingOrder x height)
    {cut : Nat} {side : Bool} {piece : Finset (Gap word)} (nonempty : piece.Nonempty)
    (membership : ∀ p : Gap word, p ∈ piece ↔ p ∈ blocks.columns i ∧
      (if side then x (gapRight word p) ≤ cut else cut < x (gapLeft word p)))
    (sameRun : ∀ p ∈ piece, ∀ q ∈ piece, gapRun word p = gapRun word q)
    (gm : g ∈ blocks.columns i) (overlap : ∀ p ∈ piece, GapOverlap x p g) :
    ∃ start n, RayRun word start n ∧ piece = rayRunColumns word start n :=
  RayRun.exists_of_endpoint_convex order nonempty sameRun (by
    intro a b p am bm _ lowerLeft upperLeft lowerRight upperRight
    have ao := overlap a am
    have bo := overlap b bm
    have touches : GapOverlap x p g :=
      ⟨upperLeft.trans_lt (max_lt ao.1 bo.1), (lt_min ao.2 bo.2).trans_le lowerRight⟩
    have aSide := (membership _).mp am |>.2
    have bSide := (membership _).mp bm |>.2
    have onSide : if side then x (gapRight word p) ≤ cut else cut < x (gapLeft word p) := by
      cases side
      · exact (lt_min aSide bSide).trans_le lowerLeft
      · exact upperRight.trans (max_le aSide bSide)
    exact (membership _).mpr
      ⟨blocks.mem_columns.mpr ((blocks.mem_columns.mp gm).trans (blocks.overlaps touches).symm), onSide⟩)

/-- If an empty cut through the highest gap has a nonempty set of
lower gaps on each side and each set belongs to one run, both sets
are automatically consecutive ray runs. -/
theorem Blocks.exists_two_run_ceiling_at_empty_cut
    (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (checked : check (drawWord x height) = true)
    (top : ∀ p q, blocks.index p = blocks.index q ↔
      topComponent checked (gapSegment order injective p) = topComponent checked (gapSegment order injective q))
    (gm : g ∈ blocks.columns i) (high : ∀ p ∈ blocks.columns i,
      p ≠ g → height (gapRun word p) < height (gapRun word g))
    (cut : Nat) (inside : x (gapLeft word g) ≤ cut ∧ cut < x (gapRight word g))
    (empty : ∀ p ∈ blocks.columns i, p ≠ g → x (gapRight word p) ≤ cut ∨ cut < x (gapLeft word p))
    (someLeft : ∃ p ∈ blocks.columns i, x (gapRight word p) ≤ cut)
    (someRight : ∃ p ∈ blocks.columns i, cut < x (gapLeft word p))
    (oneLeft : ∀ p q, p ∈ blocks.columns i → q ∈ blocks.columns i →
      x (gapRight word p) ≤ cut → x (gapRight word q) ≤ cut → gapRun word p = gapRun word q)
    (oneRight : ∀ p q, p ∈ blocks.columns i → q ∈ blocks.columns i →
      cut < x (gapLeft word p) → cut < x (gapLeft word q) → gapRun word p = gapRun word q) :
    ∃ a n b k, Nonempty (blocks.UncoveredTwoRunCeiling i height g a n b k) := by
  let left := (blocks.columns i).filter (fun p => x (gapRight word p) ≤ cut)
  let right := (blocks.columns i).filter (fun p => cut < x (gapLeft word p))
  have inLeft (p : Gap word) : p ∈ left ↔ p ∈ blocks.columns i ∧ x (gapRight word p) ≤ cut := Finset.mem_filter
  have inRight (p : Gap word) : p ∈ right ↔ p ∈ blocks.columns i ∧ cut < x (gapLeft word p) := Finset.mem_filter
  have neitherLeft : g ∉ left := fun h => inside.2.not_ge ((inLeft _).mp h).2
  have neitherRight : g ∉ right := fun h => ((inRight _).mp h).2.not_ge inside.1
  have split : blocks.columns i = insert g (left ∪ right) := by
    ext p
    rw [Finset.mem_insert, Finset.mem_union, inLeft, inRight]
    exact ⟨fun h => by
      by_cases eq : p = g
      · exact Or.inl eq
      · exact Or.inr ((empty p h eq).imp (fun hl => ⟨h, hl⟩) (fun hr => ⟨h, hr⟩)),
      fun h => h.elim (fun eq => eq.symm ▸ gm) (fun h => h.elim And.left And.left)⟩
  have apart (p q : Gap word) (pm : p ∈ blocks.columns i) (qm : q ∈ blocks.columns i)
      (pg : p ≠ g) (qg : q ≠ g) (ne : p ≠ q) : ¬ GapOverlap x p q := by
    intro overlap
    rcases empty p pm pg with pl | pr <;> rcases empty q qm qg with ql | qr
    · exact DiagramCut.gap_run_ne_of_overlap order.gaps ne overlap (oneLeft _ _ pm qm pl ql)
    · exact (qr.trans overlap.2).not_ge pl
    · exact (pr.trans overlap.1).not_ge ql
    · exact DiagramCut.gap_run_ne_of_overlap order.gaps ne overlap (oneRight _ _ pm qm pr qr)
  have touches (p : Gap word) (pm : p ∈ blocks.columns i) (ne : p ≠ g) : GapOverlap x p g := by
    by_contra no
    have path := overlap_walk_of_same_top order injective checked
      ((top p g).mp ((blocks.mem_columns.mp pm).symm.trans (blocks.mem_columns.mp gm)))
    have fixed {q : Gap word} (walk : Relation.ReflTransGen (GapOverlap x) p q) : q = p := by
      induction walk with
      | refl => rfl
      | tail _ edge ih =>
        rw [ih] at edge
        by_contra neq
        have qg : _ ≠ g := fun eq => no (eq ▸ edge)
        have qm := blocks.mem_columns.mpr ((blocks.mem_columns.mp pm).trans (blocks.overlaps edge))
        exact apart _ _ pm qm ne qg (fun eq => neq eq.symm) edge
    exact ne (fixed path).symm
  have leftNonempty : left.Nonempty := by
    obtain ⟨p, pm, edge⟩ := someLeft
    exact ⟨p, (inLeft _).mpr ⟨pm, edge⟩⟩
  have rightNonempty : right.Nonempty := by
    obtain ⟨p, pm, edge⟩ := someRight
    exact ⟨p, (inRight _).mpr ⟨pm, edge⟩⟩
  obtain ⟨a, n, l, leftEq⟩ := ray_run_at_one_side order (side := true) leftNonempty (fun p => inLeft p)
    (fun p pm q qm => oneLeft p q ((inLeft _).mp pm).1 ((inLeft _).mp qm).1
      ((inLeft _).mp pm).2 ((inLeft _).mp qm).2) gm
    (fun p pm => touches p ((inLeft _).mp pm).1 (fun eq => neitherLeft (eq ▸ pm)))
  obtain ⟨b, k, r, rightEq⟩ := ray_run_at_one_side order (side := false) rightNonempty (fun p => inRight p)
    (fun p pm q qm => oneRight p q ((inRight _).mp pm).1 ((inRight _).mp qm).1
      ((inRight _).mp pm).2 ((inRight _).mp qm).2) gm
    (fun p pm => touches p ((inRight _).mp pm).1 (fun eq => neitherRight (eq ▸ pm)))
  refine ⟨a, n, b, k, ⟨l, r, leftEq ▸ rightEq ▸ split, cut, inside,
    fun p pm => ((inLeft _).mp (leftEq.symm ▸ pm)).2,
    fun p pm => ((inRight _).mp (rightEq.symm ▸ pm)).2, ?_, ?_⟩⟩
  · intro p pm
    have both : p ∈ left ∪ right := leftEq.symm ▸ rightEq.symm ▸ pm
    exact touches p (split.symm ▸ Finset.mem_insert_of_mem both) (fun h =>
      (Finset.mem_union.mp (h ▸ both)).elim neitherLeft neitherRight)
  · intro p pm
    have both : p ∈ left ∪ right := leftEq.symm ▸ rightEq.symm ▸ pm
    exact high p (split.symm ▸ Finset.mem_insert_of_mem both) (fun h =>
      (Finset.mem_union.mp (h ▸ both)).elim neitherLeft neitherRight)

/-- The component has a highest gap split by an empty cut, with
one lower ray run on each side. -/
def Blocks.HasUncoveredTwoRunCeiling (blocks : Blocks first x)
    (height : RunIndex word → Nat) (i : Fin (blocks.boundaries + 1)) : Prop :=
  ∃ (g : Gap word) (a n b k : Nat), Nonempty (blocks.UncoveredTwoRunCeiling i height g a n b k)

end MapFolding.ComponentAssembly
