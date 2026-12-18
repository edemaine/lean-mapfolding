import MapFolding.TurnPortExposure

/-! Local wall orders for three-gap components with only internal turns. -/

namespace MapFolding.ComponentAssembly

open GluingCandidate RayDiagram StackAssembly TunnelInsertion TunnelWallOrder

variable {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
variable {first : Bool} (blocks : Blocks first x)

private structure Demand (i : Fin (blocks.boundaries + 1)) (k : Fin word.length) (p : Gap word) : Prop where
  retained : RetainedCut (blocks.columns i) k
  turn : (word.get k).switchWalls = false
  portMem : p ∈ blocks.columns i
  joins : ∃ j : Fin word.length, blocks.index j.castSucc ≠ blocks.index j.succ ∧
    GapIncident p j ∧ j.val % 2 = k.val % 2

private theorem Demand.port_distinct {i} {k : Fin word.length} {p : Gap word}
    (d : Demand blocks i k p) : p ≠ k.castSucc ∧ p ≠ k.succ := by
  obtain ⟨j, crosses, contact, side⟩ := d.joins
  obtain ⟨left, right⟩ := d.retained
  have ne : j ≠ k := fun eq => crosses
    (eq ▸ (blocks.mem_columns.mp left).symm.trans (blocks.mem_columns.mp right))
  obtain ⟨ll, lr, rl, rr⟩ := separated_cuts ne side
  rcases contact with rfl | rfl
  · exact ⟨ll, lr⟩
  · exact ⟨rl, rr⟩

private theorem exhaust {i} (small : AtMostThree blocks.index i)
    {a b c d : Gap word} (aMem : a ∈ blocks.columns i) (bMem : b ∈ blocks.columns i)
    (cMem : c ∈ blocks.columns i) (dMem : d ∈ blocks.columns i)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) : d = a ∨ d = b ∨ d = c := by
  have aAt := blocks.mem_columns.mp aMem
  exact small aAt.symm ab ac bc (aAt.symm.trans (blocks.mem_columns.mp bMem))
    (aAt.symm.trans (blocks.mem_columns.mp cMem)) (aAt.symm.trans (blocks.mem_columns.mp dMem))

private theorem ends_ne (j : Fin word.length) : j.castSucc ≠ j.succ := by
  intro eq
  have num := congrArg (fun g : Gap word => g.val) eq
  change j.val = j.val + 1 at num
  omega

private theorem consecutive_cuts {i} (small : AtMostThree blocks.index i)
    {j k : Fin word.length} (early : j < k)
    (retainedJ : RetainedCut (blocks.columns i) j) (retainedK : RetainedCut (blocks.columns i) k) :
    j.succ = k.castSucc := by
  have chronological : j.val < k.val := early
  by_contra neq
  have neq' : j.val + 1 ≠ k.val := fun eq => neq (Fin.ext eq)
  have apart : j.val + 1 < k.val := by omega
  have leftEnd : j.castSucc ≠ k.castSucc := fun eq => early.ne (Fin.ext (congrArg (fun g : Gap word => g.val) eq))
  have alternatives := exhaust blocks small retainedJ.1 retainedJ.2 retainedK.1 retainedK.2 (ends_ne j) leftEnd neq
  rcases alternatives with eq | eq | eq
  · have vals := congrArg (fun g : Gap word => g.val) eq
    change k.val + 1 = j.val at vals
    omega
  · have vals := congrArg (fun g : Gap word => g.val) eq
    change k.val + 1 = j.val + 1 at vals
    omega
  · exact (ends_ne k) eq.symm

private theorem demand_ports_of_consecutive_cuts {i} (small : AtMostThree blocks.index i)
    {j k : Fin word.length} (early : j < k) {p q : Gap word}
    (left : Demand blocks i j q) (right : Demand blocks i k p) :
    p = j.castSucc ∧ q = k.succ := by
  have middle := consecutive_cuts blocks small early left.retained right.retained
  have chronological : j.val < k.val := early
  have ends : j.castSucc ≠ k.succ := by
    intro eq
    have vals := congrArg (fun g : Gap word => g.val) eq
    change j.val = k.val + 1 at vals
    omega
  have middleNe : j.succ ≠ k.succ := middle.symm ▸ ends_ne k
  obtain ⟨qLeft, qRight⟩ := left.port_distinct
  obtain ⟨pLeft, pRight⟩ := right.port_distinct
  rw [← middle] at pLeft
  have all {g : Gap word} (mem : g ∈ blocks.columns i) : g = j.castSucc ∨ g = j.succ ∨ g = k.succ :=
    exhaust blocks small left.retained.1 left.retained.2 right.retained.2 mem (ends_ne j) ends middleNe
  exact ⟨(all right.portMem).resolve_right (fun h => h.elim pLeft pRight),
    ((all left.portMem).resolve_left qLeft).resolve_left qRight⟩

private theorem no_two_demands_at_extremum
    (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true)
    {i} (small : AtMostThree blocks.index i) {j k : Fin word.length} (early : j < k) {p q : Gap word}
    (left : Demand blocks i j q) (right : Demand blocks i k p)
    (extremum : (word.get j = .east ∧ word.get k = .west) ∨ (word.get j = .west ∧ word.get k = .east)) : False := by
  obtain ⟨rfl, rfl⟩ := demand_ports_of_consecutive_cuts blocks small early left right
  obtain ⟨leftRay, leftCross, leftAt, _⟩ := right.joins
  obtain ⟨rightRay, rightCross, rightAt, _⟩ := left.joins
  have leftJoin : leftRay.succ = j.castSucc := by
    rcases leftAt with eq | eq
    · have same : j = leftRay := Fin.ext (congrArg (fun g : Gap word => g.val) eq)
      have inBlock := (blocks.mem_columns.mp left.retained.1).symm.trans (blocks.mem_columns.mp left.retained.2)
      exact (leftCross (same ▸ inBlock)).elim
    · exact eq.symm
  have rightJoin : k.succ = rightRay.castSucc := by
    rcases rightAt with eq | eq
    · exact eq
    · have same : k = rightRay := Fin.ext (Nat.succ.inj (congrArg (fun g : Gap word => g.val) eq))
      have inBlock := (blocks.mem_columns.mp right.retained.1).symm.trans (blocks.mem_columns.mp right.retained.2)
      exact (rightCross (same ▸ inBlock)).elim
  obtain ⟨rayL, sepL, _⟩ := blocks.atBoundary leftRay leftCross
  obtain ⟨rayR, sepR, _⟩ := blocks.atBoundary rightRay rightCross
  exact no_separators_at_both_ends_of_turn_extremum order injective stations checked leftJoin
    (consecutive_cuts blocks small early left.retained right.retained) rightJoin rayL rayR extremum sepL sepR

private theorem turn_level_step (order : WordDrawingOrder x height) (level : Gap word → Nat)
    (increasing : ∀ {a b}, height (gapRun word a) < height (gapRun word b) → level a < level b)
    {j : Fin word.length} (turn : (word.get j).switchWalls = false) :
    (word.get j = .east ∧ level j.succ < level j.castSucc) ∨
      (word.get j = .west ∧ level j.castSucc < level j.succ) := by
  cases kind : word.get j with
  | north => rw [kind] at turn; cases turn
  | south => rw [kind] at turn; cases turn
  | east => exact Or.inl ⟨rfl, increasing (order.east j kind)⟩
  | west => exact Or.inr ⟨rfl, increasing (order.west j kind)⟩

private theorem no_two_demands_if_one_between
    (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true)
    {component} (small : AtMostThree blocks.index component) {j k : Fin word.length}
    {p q : Gap word} (early : j < k) (left : Demand blocks component j q)
    (right : Demand blocks component k p) (level : Gap word → Nat)
    (increasing : ∀ {a b}, height (gapRun word a) < height (gapRun word b) → level a < level b)
    (between : (level (turnInner word.get j) < level q ∧ level q < level (turnOuter word.get j)) ∨
      (level (turnInner word.get k) < level p ∧ level p < level (turnOuter word.get k))) : False := by
  obtain ⟨rfl, rfl⟩ := demand_ports_of_consecutive_cuts blocks small early left right
  have middle := consecutive_cuts blocks small early left.retained right.retained
  have notEast : Junction.west ≠ Junction.east := by decide
  rcases turn_level_step order level increasing left.turn with ⟨kindJ, stepJ⟩ | ⟨kindJ, stepJ⟩ <;>
    rcases turn_level_step order level increasing right.turn with ⟨kindK, stepK⟩ | ⟨kindK, stepK⟩
  · simp only [turnInner, turnOuter, kindJ, kindK, ↓reduceIte, ← middle] at between stepK
    omega
  · exact no_two_demands_at_extremum blocks order injective stations checked small early left right
      (Or.inl ⟨kindJ, kindK⟩)
  · exact no_two_demands_at_extremum blocks order injective stations checked small early left right
      (Or.inr ⟨kindJ, kindK⟩)
  · simp only [turnInner, turnOuter, kindJ, kindK, notEast, ↓reduceIte, ← middle] at between stepK
    omega

private theorem Demand.turn_gaps {component} {k : Fin word.length} {p : Gap word}
    (d : Demand blocks component k p) :
    turnInner word.get k ∈ blocks.columns component ∧ turnOuter word.get k ∈ blocks.columns component ∧
      turnInner word.get k ≠ turnOuter word.get k ∧ p ≠ turnInner word.get k ∧ p ≠ turnOuter word.get k := by
  have distinct := ends_ne k
  have ⟨a, b⟩ := d.retained
  have ⟨notA, notB⟩ := d.port_distinct
  by_cases east : word.get k = .east
  · simp only [turnInner, turnOuter, east, ↓reduceIte]
    exact ⟨b, a, distinct.symm, notB, notA⟩
  · simp only [turnInner, turnOuter, east, ↓reduceIte]
    exact ⟨a, b, distinct, notA, notB⟩

private theorem no_other_demand_of_between
    (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true)
    {component} (small : AtMostThree blocks.index component) {j k : Fin word.length} {p q : Gap word}
    (d : Demand blocks component j p) (other : Demand blocks component k q)
    (level : Gap word → Nat)
    (increasing : ∀ {a b}, height (gapRun word a) < height (gapRun word b) → level a < level b)
    (between : level (turnInner word.get j) < level p ∧ level p < level (turnOuter word.get j)) :
    j = k ∧ q = p := by
  rcases lt_trichotomy j k with early | rfl | late
  · exact (no_two_demands_if_one_between blocks order injective stations checked small early d other level increasing
      (Or.inl between)).elim
  · obtain ⟨inner, outer, distinct, pInner, pOuter⟩ := d.turn_gaps
    obtain ⟨_, _, _, qInner, qOuter⟩ := other.turn_gaps
    exact ⟨rfl, ((exhaust blocks small inner outer d.portMem other.portMem
      distinct pInner.symm pOuter.symm).resolve_left qInner).resolve_left qOuter⟩
  · exact (no_two_demands_if_one_between blocks order injective stations checked small late other d level increasing
      (Or.inr between)).elim

private theorem Demand.physical_levels {component} {k : Fin word.length} {p : Gap word}
    (d : Demand blocks component k p) (order : WordDrawingOrder x height) :
    height (gapRun word (turnInner word.get k)) < height (gapRun word (turnOuter word.get k)) := by
  rcases turn_level_step order (fun g => height (gapRun word g)) (fun h => h) d.turn with
    ⟨east, low⟩ | ⟨west, low⟩
  · simpa only [turnInner, turnOuter, east, ↓reduceIte] using low
  · have notEast : word.get k ≠ .east := by rw [west]; decide
    simpa only [turnInner, turnOuter, notEast, ↓reduceIte] using low

private theorem not_two_overlaps_of_between_demand
    (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true)
    {component} (small : AtMostThree blocks.index component) {k : Fin word.length} {p : Gap word}
    (d : Demand blocks component k p) (level : Gap word → Nat)
    (increasing : ∀ {a b}, height (gapRun word a) < height (gapRun word b) → level a < level b)
    (between : level (turnInner word.get k) < level p ∧ level p < level (turnOuter word.get k)) :
    ¬ GapOverlap x p (turnInner word.get k) ∨ ¬ GapOverlap x p (turnOuter word.get k) := by
  by_contra! overlap
  obtain ⟨_, _, _, neInner, neOuter⟩ := d.turn_gaps
  have diffI := DiagramCut.gap_run_ne_of_overlap order.gaps neInner overlap.1
  have diffO := DiagramCut.gap_run_ne_of_overlap order.gaps neOuter overlap.2
  have low : height (gapRun word (turnInner word.get k)) < height (gapRun word p) :=
    lt_of_le_of_ne (le_of_not_gt (fun lt => between.1.not_gt (increasing lt))) (fun eq => diffI (injective eq.symm))
  have high : height (gapRun word p) < height (gapRun word (turnOuter word.get k)) :=
    lt_of_le_of_ne (le_of_not_gt (fun lt => between.2.not_gt (increasing lt))) (fun eq => diffO (injective eq))
  obtain ⟨j, cross, port, side⟩ := d.joins
  have pAt := blocks.mem_columns.mp d.portMem
  have ⟨kLeft, kRight⟩ := d.retained
  have smallP : AtMostThree blocks.index (blocks.index p) := pAt ▸ small
  have forbidden := no_middle_port_overlapping_both_turn_gaps blocks order injective stations checked cross d.turn side port
    (pAt.symm.trans (blocks.mem_columns.mp kLeft)) (pAt.symm.trans (blocks.mem_columns.mp kRight)) smallP
  by_cases east : word.get k = .east <;>
    simp only [turnInner, turnOuter, east, ↓reduceIte] at low high overlap
  · exact forbidden overlap.2 overlap.1 ⟨(min_le_right _ _).trans_lt low, high.trans_le (le_max_left _ _)⟩
  · exact forbidden overlap.1 overlap.2 ⟨(min_le_left _ _).trans_lt low, high.trans_le (le_max_right _ _)⟩

private theorem exists_levels_exposing_turn_ports
    (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true)
    {component} (small : AtMostThree blocks.index component) :
    ∃ level : Gap word → Nat,
      (∀ {a b}, a ∈ blocks.columns component → b ∈ blocks.columns component →
        GapOverlap x a b → height (gapRun word a) < height (gapRun word b) → level a < level b) ∧
      (∀ {k p}, Demand blocks component k p →
        level p < level (turnInner word.get k) ∨ level (turnOuter word.get k) < level p) := by
  classical
  let key (p : Gap word) := toLex (height (gapRun word p), p)
  have keyInjective : Function.Injective key := fun _ _ h => congrArg Prod.snd (toLex.injective h)
  obtain ⟨rank, distinct, compare⟩ := exists_rank_of_coordinates (n := word.length + 1) (by simp) keyInjective
  let old (g : Gap word) := (rank g).val
  have increasing {a b : Gap word} (low : height (gapRun word a) < height (gapRun word b)) :
      old a < old b := (compare _ _).mpr (Prod.Lex.toLex_lt_toLex.mpr (Or.inl low))
  by_cases unset : ∃ (k : Fin word.length) (p : Gap word), Demand blocks component k p ∧
      old (turnInner word.get k) < old p ∧ old p < old (turnOuter word.get k)
  · obtain ⟨k, p, d, bad⟩ := unset
    let a := turnInner word.get k
    let b := turnOuter word.get k
    have oldLow : old a < old p := bad.1
    have oldHigh : old p < old b := bad.2
    obtain ⟨am, bm, ab, pa, pb⟩ := d.turn_gaps
    have exhaust' {g : Gap word} (mem : g ∈ blocks.columns component) : g = a ∨ g = b ∨ g = p :=
      exhaust blocks small am bm d.portMem mem ab pa.symm pb.symm
    have disjoint := not_two_overlaps_of_between_demand blocks order injective stations checked small d old increasing bad
    change p ≠ a at pa
    change p ≠ b at pb
    change a ≠ b at ab
    let putFirst := ¬ GapOverlap x p a
    let level (v : Gap word) : Nat :=
      if v = p then (if putFirst then 0 else 2)
      else if v = a then (if putFirst then 1 else 0)
      else if putFirst then 2 else 1
    have firstValues (h : putFirst) : level p = 0 ∧ level a = 1 ∧ level b = 2 := by
      simp [level, h, pa.symm, pb.symm, ab.symm]
    have lastValues (h : ¬ putFirst) : level p = 2 ∧ level a = 0 ∧ level b = 1 := by
      simp [level, h, pa.symm, pb.symm, ab.symm]
    refine ⟨level, ?_, ?_⟩
    · intro i j hi hj overlap low
      have original := increasing low
      by_cases choice : putFirst
      · obtain ⟨pValue, aValue, bValue⟩ := firstValues choice
        rcases exhaust' hi with rfl | rfl | rfl <;> rcases exhaust' hj with rfl | rfl | rfl <;>
          simp only [pValue, aValue, bValue] <;>
          first | omega | exact (choice overlap.symm).elim
      · have noOverlap := disjoint.resolve_left choice
        obtain ⟨pValue, aValue, bValue⟩ := lastValues choice
        rcases exhaust' hi with rfl | rfl | rfl <;> rcases exhaust' hj with rfl | rfl | rfl <;>
          simp only [pValue, aValue, bValue] <;>
          first | omega | exact (noOverlap overlap).elim
    · intro j q other
      obtain ⟨sameCut, samePort⟩ :=
        no_other_demand_of_between blocks order injective stations checked small d other old increasing bad
      rw [← sameCut, samePort]
      change level p < level a ∨ level b < level p
      by_cases choice : putFirst
      · have ⟨pValue, aValue, _⟩ := firstValues choice
        exact Or.inl (by omega)
      · have ⟨pValue, _, bValue⟩ := lastValues choice
        exact Or.inr (by omega)
  · refine ⟨old, fun _ _ _ below => increasing below, ?_⟩
    intro k p d
    obtain ⟨_, _, _, neInner, neOuter⟩ := d.turn_gaps
    have neqA : old p ≠ old (turnInner word.get k) := fun eq => neInner (distinct (Fin.ext eq))
    have neqB : old p ≠ old (turnOuter word.get k) := fun eq => neOuter (distinct (Fin.ext eq))
    have misses : ¬ (old (turnInner word.get k) < old p ∧ old p < old (turnOuter word.get k)) :=
      fun h => unset ⟨k, p, d, h⟩
    omega


/-- A component with at most three gaps and no internal rays admits
a local wall order that preserves overlaps and exposes joining walls. -/
theorem exists_local_wall_order_of_three_gap_component_with_only_turns
    (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true)
    {component} (small : AtMostThree blocks.index component)
    (onlyTurns : ∀ k : Fin word.length, RetainedCut (blocks.columns component) k →
      (word.get k).switchWalls = false) :
    Nonempty (blocks.LocalWallOrder height component) := by
  obtain ⟨level, preserves, exposed⟩ := exists_levels_exposing_turn_ports blocks order injective stations checked small
  obtain ⟨rank, distinct, ordered, laminar, nested⟩ := exists_height_nested_ranks level
  let coords (p : Wall word.length) : Nat := (rank p).val
  let cols := blocks.columns component
  have nestedGaps {g k} (gm : g ∈ cols) (km : k ∈ cols) (overlap : GapOverlap x g k)
      (low : height (gapRun word g) < height (gapRun word k)) :
      InsideTunnel (coordinateInterval coords g) (coordinateInterval coords k) :=
    nested (preserves gm km overlap low)
  have turnOrder {k : Fin word.length} (kept : RetainedCut cols k) :
      InsideTunnel (coordinateInterval coords (turnInner word.get k))
        (coordinateInterval coords (turnOuter word.get k)) := by
    have turn := onlyTurns k kept
    have overlap := RayStationStack.incident_gaps_overlap_of_turn order turn
    cases kind : word.get k with
    | north => rw [kind] at turn; cases turn
    | south => rw [kind] at turn; cases turn
    | east => simpa only [turnInner, turnOuter, kind, ↓reduceIte] using
        (nestedGaps kept.2 kept.1 overlap.symm (order.east k kind))
    | west =>
      have notEast : word.get k ≠ .east := by rw [kind]; decide
      simpa only [turnInner, turnOuter, notEast, ↓reduceIte] using
        (nestedGaps kept.1 kept.2 overlap (order.west k kind))
  let partialOrder : PartialWallOrder first word.get cols := {
    coord := coords
    distinct := by
      intro p _ q _ eq
      exact distinct (Fin.ext eq)
    ordered := fun g _ => ordered g
    laminar := fun _ _ ne => laminar ne
    step := by
      intro k kept
      have h := turnOrder kept
      have turn := onlyTurns k kept
      cases kind : word.get k with
      | north => rw [kind] at turn; cases turn
      | south => rw [kind] at turn; cases turn
      | east => simpa only [turnInner, turnOuter, kind, ↓reduceIte, TunnelStep] using h
      | west =>
        have notEast : word.get k ≠ .east := by rw [kind]; decide
        simpa only [turnInner, turnOuter, notEast, ↓reduceIte, TunnelStep] using h
    links := by
      intro j k hj hk ne side _ _
      obtain ⟨ll, lr, rl, rr⟩ := separated_cuts ne side
      have choices := exhaust blocks small hj.1 hj.2 hk.1 hk.2 (ends_ne j) ll rl
      exact (choices.elim lr.symm (fun h => h.elim rr.symm (ends_ne k).symm)).elim }
  refine ⟨⟨partialOrder, nestedGaps, ?_⟩⟩
  intro j crosses p port mem b k retained side a
  have d : Demand blocks component k p := ⟨retained, onlyTurns k retained, mem, j, crosses, port, side.symm⟩
  have moved := (exposed d).imp (fun h => nested h) (fun h => nested h)
  obtain ⟨_, _, _, notInner, notOuter⟩ := d.turn_gaps
  have clear := (walls_exposed_at_turn_iff coords (fun g => ordered g) d.turn p
    (turnOrder retained) (laminar notOuter) (laminar notInner)).mpr
      (fun inside => moved.elim id (fun outside => (Nat.lt_asymm inside.1 outside.1).elim))
  exact clear a b

end MapFolding.ComponentAssembly
