import MapFolding.CommonSectionOrders
import MapFolding.ThreeGapInterfaces

/-! A turn component with only one disjoint pair can still be nested in
height order. The two disjoint gaps can turn only at opposite ends. -/

namespace MapFolding.ComponentAssembly.Blocks

open GluingCandidate RayDiagram StackAssembly TunnelInsertion TunnelWallOrder

variable {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
variable {first : Bool} (blocks : Blocks first x) {i : Fin (blocks.boundaries + 1)}

/-- All distinct gaps in the component overlap except for the indicated
pair, given in geometric order. -/
structure OneDisjointPair (i : Fin (blocks.boundaries + 1)) (a b : Gap word) : Prop where
  leftMem : a ∈ blocks.columns i
  rightMem : b ∈ blocks.columns i
  separated : x (gapRight word a) ≤ x (gapLeft word b)
  unique : ∀ {p q}, p ∈ blocks.columns i → q ∈ blocks.columns i → p ≠ q → ¬ GapOverlap x p q →
    (p = a ∧ q = b) ∨ (p = b ∧ q = a)

/-- There are two different unordered pairs of distinct nonoverlapping gaps. -/
def HasTwoDisjointPairs (i : Fin (blocks.boundaries + 1)) : Prop :=
  ∃ a ∈ blocks.columns i, ∃ b ∈ blocks.columns i, a ≠ b ∧ ¬ GapOverlap x a b ∧
    ∃ p ∈ blocks.columns i, ∃ q ∈ blocks.columns i, p ≠ q ∧ ¬ GapOverlap x p q ∧
      ¬ ((p = a ∧ q = b) ∨ (p = b ∧ q = a))

/-- A component with fewer than two disjoint pairs is either pairwise
overlapping or has a unique disjoint pair in geometric order. -/
theorem commonSection_or_oneDisjointPair_of_not_two
    (ordered : ∀ g, x (gapLeft word g) < x (gapRight word g))
    (few : ¬ blocks.HasTwoDisjointPairs i) :
    blocks.CommonSection i ∨ ∃ a b, blocks.OneDisjointPair i a b := by
  classical
  by_cases common : blocks.CommonSection i
  · exact Or.inl common
  · have missing := mt blocks.commonSection_iff_pairwise_overlap.mpr common
    push Not at missing
    obtain ⟨a, ha, b, hb, no⟩ := missing
    have ne : a ≠ b := fun eq => no (by subst b; exact ⟨ordered a, ordered a⟩)
    have unique {p q} (hp : p ∈ blocks.columns i) (hq : q ∈ blocks.columns i) (neq : p ≠ q)
        (missing : ¬ GapOverlap x p q) : (p = a ∧ q = b) ∨ (p = b ∧ q = a) := by
      by_contra other
      exact few ⟨a, ha, b, hb, ne, no, p, hp, q, hq, neq, missing, other⟩
    by_cases left : x (gapRight word a) ≤ x (gapLeft word b)
    · exact Or.inr ⟨a, b, ha, hb, left, unique⟩
    · have right : x (gapRight word b) ≤ x (gapLeft word a) :=
        le_of_not_gt fun gt => no ⟨gt, lt_of_not_ge left⟩
      exact Or.inr ⟨b, a, hb, ha, right, fun hp hq neq missing => (unique hp hq neq missing).symm⟩

variable {a b : Gap word} (pair : blocks.OneDisjointPair i a b)

include pair

theorem OneDisjointPair.not_overlap : ¬ GapOverlap x a b :=
  fun overlap => overlap.2.not_ge pair.separated

theorem OneDisjointPair.ne (ordered : ∀ g, x (gapLeft word g) < x (gapRight word g)) : a ≠ b :=
  fun eq => (ordered a).not_ge (eq ▸ pair.separated)

private theorem OneDisjointPair.overlap_left {g : Gap word} (hg : g ∈ blocks.columns i)
    (neA : g ≠ a) (neB : g ≠ b) : GapOverlap x a g := by
  by_contra none
  rcases pair.unique pair.leftMem hg neA.symm none with h | h
  · exact neB h.2
  · exact neA h.2

private theorem OneDisjointPair.overlap_right {g : Gap word} (hg : g ∈ blocks.columns i)
    (neA : g ≠ a) (neB : g ≠ b) : GapOverlap x b g := by
  by_contra none
  rcases pair.unique pair.rightMem hg neB.symm none with h | h
  · exact neB h.2
  · exact neA h.2

omit pair in
private theorem turn_ends {j : Fin word.length} (turn : (word.get j).switchWalls = false) :
    (gapLeft word j.castSucc = markerPoint j ∧ gapLeft word j.succ = markerPoint j) ∨
      (gapRight word j.castSucc = markerPoint j ∧ gapRight word j.succ = markerPoint j) := by
  have flip := travel_reverses_at_turn turn
  change goingRight word (j.val + 1) = !goingRight word j.val at flip
  cases dir : goingRight word j.val <;> simp [gapLeft, gapRight, markerPoint, flip, dir, Fin.ext_iff]

omit pair in
private theorem other_gap_at_turn (order : WordDrawingOrder x height)
    {j : Fin word.length} (kept : RetainedCut (blocks.columns i) j) (turn : (word.get j).switchWalls = false)
    {p : Gap word} (incident : GapIncident p j) :
    ∃ g ∈ blocks.columns i, GapIncident g j ∧ g ≠ p ∧ GapOverlap x p g ∧
      ((gapLeft word p = markerPoint j ∧ gapLeft word g = markerPoint j) ∨
        (gapRight word p = markerPoint j ∧ gapRight word g = markerPoint j)) := by
  have ne : j.castSucc ≠ j.succ := (show j.castSucc < j.succ from Nat.lt_succ_self _).ne
  have overlap := RayStationStack.incident_gaps_overlap_of_turn order turn
  have ends := turn_ends turn
  rcases incident with rfl | rfl
  · exact ⟨_, kept.2, Or.inr rfl, ne.symm, overlap, ends⟩
  · exact ⟨_, kept.1, Or.inl rfl, ne, overlap.symm, ends.imp And.symm And.symm⟩

private theorem OneDisjointPair.left_gap_turns_at_left_end
    (order : WordDrawingOrder x height) {j : Fin word.length} (kept : RetainedCut (blocks.columns i) j)
    (turn : (word.get j).switchWalls = false) (incident : GapIncident a j) :
    gapLeft word a = markerPoint j := by
  obtain ⟨g, hg, _, neA, overlap, ends⟩ := blocks.other_gap_at_turn order kept turn incident
  have neB : g ≠ b := fun eq => pair.not_overlap blocks (eq ▸ overlap)
  have far := pair.overlap_right blocks hg neA neB
  rcases ends with ⟨left, _⟩ | ⟨right, endG⟩
  · exact left
  · exact (far.1.not_ge (by rw [endG, ← right]; exact pair.separated)).elim

private theorem OneDisjointPair.right_gap_turns_at_right_end
    (order : WordDrawingOrder x height) {j : Fin word.length} (kept : RetainedCut (blocks.columns i) j)
    (turn : (word.get j).switchWalls = false) (incident : GapIncident b j) :
    gapRight word b = markerPoint j := by
  obtain ⟨g, hg, _, neB, overlap, ends⟩ := blocks.other_gap_at_turn order kept turn incident
  have neA : g ≠ a := fun eq => pair.not_overlap blocks (eq ▸ overlap.symm)
  have far := pair.overlap_left blocks hg neA neB
  rcases ends with ⟨left, endG⟩ | ⟨right, _⟩
  · exact (far.2.not_ge (by rw [endG, ← left]; exact pair.separated)).elim
  · exact right

/-- Any gap overlaps at least one of the two distinct columns of an
internal turn when the component has just one disjoint pair. -/
private theorem OneDisjointPair.overlap_one_of_incident (order : WordDrawingOrder x height)
    {k : Fin word.length} (hk : RetainedCut (blocks.columns i) k) {p : Gap word} (hp : p ∈ blocks.columns i) :
    ∃ g : Gap word, GapIncident g k ∧ GapOverlap x p g := by
  by_contra! no
  have na := no k.castSucc (Or.inl rfl)
  have nb := no k.succ (Or.inr rfl)
  have apartA : p ≠ k.castSucc := fun eq => na ⟨eq ▸ order.gaps p, eq ▸ order.gaps p⟩
  have apartB : p ≠ k.succ := fun eq => nb ⟨eq ▸ order.gaps p, eq ▸ order.gaps p⟩
  have pairNe := pair.ne blocks order.gaps
  have ne : k.castSucc ≠ k.succ := (show k.castSucc < k.succ from Nat.lt_succ_self _).ne
  rcases pair.unique hp hk.1 apartA na with ⟨pa, ca⟩ | ⟨pa, ca⟩ <;>
    rcases pair.unique hp hk.2 apartB nb with ⟨pb, cb⟩ | ⟨pb, cb⟩
  · exact ne (ca.trans cb.symm)
  · exact pairNe (pa.symm.trans pb)
  · exact pairNe (pb.symm.trans pa)
  · exact ne (ca.trans cb.symm)

/-- A turn-only component with just one disjoint pair admits a forest
regardless of component size or the heights of the disjoint gaps. -/
theorem exists_turn_forest_of_one_disjoint_pair
    (turns : blocks.InternalTurns i)
    (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true) :
    ∃ forest : TunnelForest (Gap word), blocks.TurnContainments height i forest.inside := by
  obtain ⟨_, phase⟩ := blocks.exists_right_end_parity turns order injective stations checked
  have oneEnd {g : Gap word} {j : Fin word.length}
      (left : gapLeft word g = markerPoint j) (right : gapRight word g = markerPoint j) : False :=
    (order.gaps g).not_ge (by rw [left, right])
  apply blocks.exists_turn_forest_of_local_overlaps turns order injective stations checked
  · intro j k hj hk ne side
    have jm := blocks.turn_end_mem hj (Or.inl rfl)
    have km := blocks.turn_end_mem hk (Or.inr rfl)
    have ja := turnInner_mem word.get j
    have kb := turnOuter_mem word.get k
    have ends := blocks.same_end_of_same_folded_side phase jm km ja kb side
    by_contra none
    have apart := TunnelForest.separate_turn_columns (word := word.get) ne side (Or.inl rfl) (Or.inr rfl)
    rcases pair.unique jm km apart none with ⟨jaEq, kbEq⟩ | ⟨jaEq, kbEq⟩
    · have jl := pair.left_gap_turns_at_left_end blocks order hj (turns j hj) (jaEq ▸ ja)
      have kr := pair.right_gap_turns_at_right_end blocks order hk (turns k hk) (kbEq ▸ kb)
      rw [jaEq, kbEq] at ends
      exact ends.elim (fun h => oneEnd h.2 kr) (fun h => oneEnd jl h.1)
    · have jr := pair.right_gap_turns_at_right_end blocks order hj (turns j hj) (jaEq ▸ ja)
      have kl := pair.left_gap_turns_at_left_end blocks order hk (turns k hk) (kbEq ▸ kb)
      rw [jaEq, kbEq] at ends
      exact ends.elim (fun h => oneEnd h.1 jr) (fun h => oneEnd kl h.2)
  · intro k p hk hp _
    exact pair.overlap_one_of_incident blocks order hk hp

/-- If there is an internal ray, its two columns are precisely the
disjoint pair, in their geometric order. -/
theorem OneDisjointPair.ray_ends (order : WordDrawingOrder x height)
    {j : Fin word.length} (kept : RetainedCut (blocks.columns i) j) (ray : (word.get j).switchWalls = true) :
    leftTunnelColumn word j = a ∧ rightTunnelColumn word j = b := by
  let l := leftTunnelColumn word j
  let r := rightTunnelColumn word j
  obtain ⟨hl, hr⟩ := adjacent_ray_gaps j ray
  change gapRight word l = markerPoint j at hl
  change gapLeft word r = markerPoint j at hr
  have no : ¬ GapOverlap x l r := by
    intro ol
    exact ol.2.not_ge (by rw [hl, hr])
  have ne : l ≠ r := fun eq => no ⟨eq ▸ order.gaps l, eq ▸ order.gaps l⟩
  have mem : l ∈ blocks.columns i ∧ r ∈ blocks.columns i := by
    cases dir : goingRight word j.val
    · simpa only [l, r, leftTunnelColumn, rightTunnelColumn, dir, Bool.false_eq_true, ↓reduceIte] using kept.symm
    · simpa only [l, r, leftTunnelColumn, rightTunnelColumn, dir, ↓reduceIte] using And.intro kept.1 kept.2
  rcases pair.unique mem.1 mem.2 ne no with eq | ⟨lb, ra⟩
  · exact eq
  · rw [lb] at hl
    rw [ra] at hr
    have left := order.gaps a
    have right := order.gaps b
    have sep := pair.separated
    rw [hr] at left
    rw [hl] at right
    omega

/-- A component with just one disjoint pair has at most one internal ray. -/
theorem OneDisjointPair.internal_ray_unique (order : WordDrawingOrder x height)
    {j k : Fin word.length}
    (hj : RetainedCut (blocks.columns i) j) (hk : RetainedCut (blocks.columns i) k)
    (rayJ : (word.get j).switchWalls = true) (rayK : (word.get k).switchWalls = true) : j = k := by
  obtain ⟨jl, jr⟩ := pair.ray_ends blocks order hj rayJ
  obtain ⟨kl, kr⟩ := pair.ray_ends blocks order hk rayK
  have left := congrArg Fin.val (jl.trans kl.symm)
  have right := congrArg Fin.val (jr.trans kr.symm)
  apply Fin.ext
  cases dirJ : goingRight word j.val <;> cases dirK : goingRight word k.val <;>
    simp only [leftTunnelColumn, rightTunnelColumn, dirJ, dirK, Bool.false_eq_true, ↓reduceIte,
      Fin.val_castSucc, Fin.val_succ] at left right <;> omega

/-- Every other gap straddles an internal ray and is higher than its
two incident gaps. -/
theorem OneDisjointPair.through_and_higher (order : WordDrawingOrder x height)
    (injective : Function.Injective height) (checked : check (drawWord x height) = true)
    {j : Fin word.length} (kept : RetainedCut (blocks.columns i) j) (ray : (word.get j).switchWalls = true)
    {g : Gap word} (mem : g ∈ blocks.columns i) (neA : g ≠ a) (neB : g ≠ b) :
    InGap x (markerPoint j) g ∧ height (gapRun word j.castSucc) < height (gapRun word g) := by
  obtain ⟨l, r⟩ := pair.ray_ends blocks order kept ray
  obtain ⟨left, right⟩ := adjacent_ray_gaps j ray
  rw [l] at left
  rw [r] at right
  have crossL := (pair.overlap_left blocks mem neA neB).2
  have crossR := (pair.overlap_right blocks mem neA neB).1
  rw [left] at crossL
  rw [right] at crossR
  have through : InGap x (markerPoint j) g := ⟨crossL, crossR⟩
  have matched := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp checked).1).2
  exact ⟨through, RayStationStack.through_higher order injective matched ray through⟩

/-- A lowest gap other than the two ray gaps must extend past at
least one end of their combined span. Otherwise it would be a
constrained gap with a visible ray and only two lower overlapping gaps. -/
theorem OneDisjointPair.lowest_gap_extends_past_ray_gaps
    (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (checked : check (drawWord x height) = true)
    {j : Fin word.length} (kept : RetainedCut (blocks.columns i) j) (ray : (word.get j).switchWalls = true)
    {g : Gap word} (mem : g ∈ blocks.columns i) (neA : g ≠ a) (neB : g ≠ b)
    (lowest : ∀ p ∈ blocks.columns i, p ≠ a → p ≠ b → height (gapRun word g) ≤ height (gapRun word p)) :
    x (gapLeft word g) < x (gapLeft word a) ∨ x (gapRight word b) < x (gapRight word g) := by
  obtain ⟨near, far⟩ := pair.ray_ends blocks order kept ray
  obtain ⟨pass, above⟩ := pair.through_and_higher blocks order injective checked kept ray mem neA neB
  have onlyLower {p : Gap word} (lower : height (gapRun word p) < height (gapRun word g))
      (overlap : GapOverlap x p g) : p = j.castSucc ∨ p = j.succ := by
    have hp := blocks.mem_columns.mpr ((blocks.mem_columns.mp mem).trans (blocks.overlaps overlap).symm)
    have ends : p = a ∨ p = b := by
      by_contra! neither
      exact lower.not_ge (lowest p hp neither.1 neither.2)
    rw [← near, ← far] at ends
    cases dir : goingRight word j.val
    · simpa [leftTunnelColumn, rightTunnelColumn, dir, or_comm] using ends
    · simpa [leftTunnelColumn, rightTunnelColumn, dir] using ends
  have uncovered := through_gap_unconstrained_of_only_lower_ray_gaps order injective checked ray pass onlyLower
  obtain ⟨runA, runB⟩ := adjacent_ray_runs j ray
  rw [near] at runA
  rw [far] at runB
  let seg := RayFaceAccounting.gapSegment order injective
  have levels (p : Gap word) : (seg p).run.height = height (gapRun word p) :=
    RayFaceAccounting.gapSegment_height order injective p
  have sameRun : (seg a).run = (seg b).run :=
    drawWord_run_eq_of_height injective (seg a).runMem (seg b).runMem (by rw [levels, levels, runA, runB])
  have below : (seg a).run.height < (seg g).run.height := by rwa [levels, levels, runA]
  have lowLeft := ((seg a).bounds checked).1
  have lowRight := ((seg b).bounds checked).2
  rw [← sameRun] at lowRight
  by_contra! bounds
  have covered : constrained (drawWord x height) (seg g).run (x (gapLeft word g)) (x (gapRight word g)) = true :=
    (constrained_iff _ _ _ _).mpr fun _ lo hi => ⟨(seg a).run, (seg a).runMem, below,
      lowLeft.trans (bounds.1.trans lo), hi.trans_le (bounds.2.trans lowRight)⟩
  exact Bool.false_ne_true (uncovered.symm.trans covered)

/-- If a third gap overlaps both gaps of an internal ray, and those
two are the only disjoint pair, the ray must be a word endpoint.
A lowest through gap extends beyond the two ray gaps, so the end it
passes has neither an internal turn nor a separator. -/
theorem OneDisjointPair.internal_ray_is_terminal
    (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true)
    {j : Fin word.length} (hj : RetainedCut (blocks.columns i) j) (ray : (word.get j).switchWalls = true)
    (third : ∃ g ∈ blocks.columns i, g ≠ a ∧ g ≠ b) :
    j.val = 0 ∨ j.val + 1 = word.length := by
  classical
  by_contra! middle
  let eligible := (blocks.columns i).filter (fun g => g ≠ a ∧ g ≠ b)
  have eligibleMem {g} : g ∈ eligible ↔ g ∈ blocks.columns i ∧ g ≠ a ∧ g ≠ b := Finset.mem_filter
  let level (g : Gap word) := height (gapRun word g)
  obtain ⟨p, mp, pa, pb⟩ := third
  obtain ⟨g, hg, lowest⟩ := Finset.exists_min_image eligible level ⟨p, eligibleMem.mpr ⟨mp, pa, pb⟩⟩
  obtain ⟨mg, ga, gb⟩ := eligibleMem.mp hg
  obtain ⟨near, far⟩ := pair.ray_ends blocks order hj ray
  obtain ⟨endA, endB⟩ := adjacent_ray_gaps j ray
  rw [near] at endA
  rw [far] at endB
  obtain ⟨runA, runB⟩ := adjacent_ray_runs j ray
  rw [near] at runA
  rw [far] at runB
  have above := (pair.through_and_higher blocks order injective checked hj ray mg ga gb).2
  have clear := (simpleCenterline_drawWord_iff_of_order order injective stations).mp
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp checked).1).1
  have cannotPass {k : Fin word.length} {p : Gap word}
      (endpt : p = a ∨ p = b) (member : p ∈ blocks.columns i)
      (incident : GapIncident p k) (different : k ≠ j) (bottom : level p < level g) :
      ¬ InGap x (markerPoint k) g := by
    intro pass
    by_cases crosses : blocks.index k.castSucc ≠ blocks.index k.succ
    · obtain ⟨_, sep, _⟩ := blocks.atBoundary k crosses
      exact (sep.separated g).elim pass.2.not_ge pass.1.not_ge
    · have same := not_not.mp crosses
      have kept : RetainedCut (blocks.columns i) k := by
        rcases incident with rfl | rfl
        · exact ⟨member, blocks.mem_columns.mpr ((blocks.mem_columns.mp member).trans same)⟩
        · exact ⟨blocks.mem_columns.mpr ((blocks.mem_columns.mp member).trans same.symm), member⟩
      have turn : (word.get k).switchWalls = false := Bool.eq_false_iff.mpr
        fun rayK => different (pair.internal_ray_unique blocks order kept hj rayK ray)
      obtain ⟨q, mq, qAt, away, overlap, _⟩ := blocks.other_gap_at_turn order kept turn incident
      have distinct : q ≠ a ∧ q ≠ b := by
        rcases endpt with rfl | rfl
        · exact ⟨away, fun eq => pair.not_overlap blocks (eq ▸ overlap)⟩
        · exact ⟨fun eq => pair.not_overlap blocks (eq ▸ overlap.symm), away⟩
      have top := lowest q (eligibleMem.mpr ⟨mq, distinct⟩)
      have outside := height_outside_turn_of_through order injective stations clear turn pass
      change height (gapRun word p) < height (gapRun word g) at bottom
      change height (gapRun word g) ≤ height (gapRun word q) at top
      rcases incident with rfl | rfl <;> rcases qAt with rfl | rfl <;>
        rcases outside with ⟨_, _⟩ | ⟨_, _⟩ <;> first | exact away rfl | omega
  have another {p : Gap word} (incident : GapIncident p j) :
      ∃ k : Fin word.length, GapIncident p k ∧ k ≠ j := by
    rcases incident with rfl | rfl
    · let k : Fin word.length := ⟨j.val - 1, (Nat.sub_le ..).trans_lt j.isLt⟩
      have step : k.val + 1 = j.val := by dsimp [k]; omega
      exact ⟨k, Or.inr (Fin.ext step.symm), fun eq => by have h := congrArg Fin.val eq; omega⟩
    · let k : Fin word.length := ⟨j.val + 1, by have lt := j.isLt; omega⟩
      exact ⟨k, Or.inl rfl, fun eq => Nat.succ_ne_self _ (congrArg Fin.val eq)⟩
  have rayIncidence : GapIncident a j ∧ GapIncident b j := by
    rw [← near, ← far]
    cases dir : goingRight word j.val <;> simp [GapIncident, leftTunnelColumn, rightTunnelColumn, dir]
  rcases pair.lowest_gap_extends_past_ray_gaps blocks order injective checked hj ray mg ga gb
      (fun t mt ta tb => lowest t (eligibleMem.mpr ⟨mt, ta, tb⟩)) with past | past
  · obtain ⟨k, incident, different⟩ := another rayIncidence.1
    have low : level a < level g := by simpa only [level, runA] using above
    apply cannotPass (Or.inl rfl) pair.leftMem incident different low
    rcases incident_end incident with endK | endK
    · rw [← endK]
      exact ⟨past, (pair.overlap_left blocks mg ga gb).1⟩
    · exact (different (markerPoint_injective (endK.symm.trans endA))).elim
  · obtain ⟨k, incident, different⟩ := another rayIncidence.2
    have low : level b < level g := by simpa only [level, runB] using above
    apply cannotPass (Or.inr rfl) pair.rightMem incident different low
    rcases incident_end incident with endK | endK
    · exact (different (markerPoint_injective (endK.symm.trans endB))).elim
    · rw [← endK]
      exact ⟨(pair.overlap_right blocks mg ga gb).2, past⟩

omit pair in
private theorem terminal_point_of_no_cut {p : WordPoint word}
    (no : ∀ j : Fin word.length, p ≠ markerPoint j) : p = 0 ∨ p = Fin.last (word.length + 1) := by
  by_contra! interior
  have lower : p.val ≠ 0 := Fin.val_injective.ne interior.1
  have upper : p.val ≠ word.length + 1 := Fin.val_injective.ne interior.2
  let j : Fin word.length := ⟨p.val - 1, by have := p.isLt; omega⟩
  apply no j
  apply Fin.ext
  change p.val = p.val - 1 + 1
  omega

/-- In the turn-only case, the disjoint gaps are the two terminal gaps:
their inward endpoints are in the interior of another gap and cannot
be joining cuts or turns. -/
theorem OneDisjointPair.turn_only_at_word_ends
    (order : WordDrawingOrder x height) (turns : blocks.InternalTurns i)
    (third : ∃ g ∈ blocks.columns i, g ≠ a ∧ g ≠ b) :
    (a = 0 ∨ a = Fin.last word.length) ∧ (b = 0 ∨ b = Fin.last word.length) := by
  obtain ⟨g, mg, ga, gb⟩ := third
  have ag := pair.overlap_left blocks mg ga gb
  have bg := pair.overlap_right blocks mg ga gb
  have retained {j : Fin word.length} {p : Gap word} (hp : p ∈ blocks.columns i)
      (incident : GapIncident p j) (pass : InGap x (markerPoint j) g) : RetainedCut (blocks.columns i) j := by
    by_cases cross : blocks.index j.castSucc ≠ blocks.index j.succ
    · have separated := (blocks.atBoundary j cross).2.1.separated g
      exact (separated.elim pass.2.not_ge pass.1.not_ge).elim
    · have eq := not_not.mp cross
      rcases incident with rfl | rfl
      · exact ⟨hp, blocks.mem_columns.mpr ((blocks.mem_columns.mp hp).trans eq)⟩
      · exact ⟨blocks.mem_columns.mpr ((blocks.mem_columns.mp hp).trans eq.symm), hp⟩
  have aEnd := terminal_point_of_no_cut (p := gapRight word a) (by
    intro j atCut
    have incidence : GapIncident a j := by
      cases dir : goingRight word a.val <;>
        simp only [gapRight, dir, Bool.false_eq_true, ↓reduceIte, markerPoint,
          Fin.ext_iff, Fin.val_castSucc, Fin.val_succ, GapIncident] at atCut ⊢ <;> omega
    have pass : InGap x (markerPoint j) g := atCut ▸ ⟨ag.2, pair.separated.trans_lt bg.1⟩
    have hk := retained pair.leftMem incidence pass
    have left := pair.left_gap_turns_at_left_end blocks order hk (turns j hk) incidence
    exact (order.gaps a).not_ge (by rw [left, atCut]))
  have bEnd := terminal_point_of_no_cut (p := gapLeft word b) (by
    intro j atCut
    have incidence : GapIncident b j := by
      cases dir : goingRight word b.val <;>
        simp only [gapLeft, dir, Bool.false_eq_true, ↓reduceIte, markerPoint,
          Fin.ext_iff, Fin.val_castSucc, Fin.val_succ, GapIncident] at atCut ⊢ <;> omega
    have pass : InGap x (markerPoint j) g := atCut ▸ ⟨ag.2.trans_le pair.separated, bg.1⟩
    have hk := retained pair.rightMem incidence pass
    have right := pair.right_gap_turns_at_right_end blocks order hk (turns j hk) incidence
    exact (order.gaps b).not_ge (by rw [atCut, right]))
  constructor
  · cases dir : goingRight word a.val <;>
      simp only [gapRight, dir, Bool.false_eq_true, ↓reduceIte, Fin.ext_iff, Fin.val_castSucc,
        Fin.val_succ, Fin.val_zero, Fin.val_last] at aEnd ⊢ <;> have := a.isLt <;> omega
  · cases dir : goingRight word b.val <;>
      simp only [gapLeft, dir, Bool.false_eq_true, ↓reduceIte, Fin.ext_iff, Fin.val_castSucc,
        Fin.val_succ, Fin.val_zero, Fin.val_last] at bEnd ⊢ <;> have := b.isLt <;> omega

end MapFolding.ComponentAssembly.Blocks
