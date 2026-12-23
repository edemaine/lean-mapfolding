import MapFolding.RisingOverlap
import MapFolding.TurnSweep

/-! In a turn-only component the two geometric ends have opposite folded
sides. A sweep orders its tunnels in one chain and satisfies the two
noncrossing rules by how it introduces and closes interval pairs. -/

namespace MapFolding.ComponentAssembly

open GluingCandidate RayDiagram RayDiagram.Segment RayFaceAccounting RayParity RayStationStack TunnelForest TunnelInsertion TunnelWallOrder

variable {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
variable {first : Bool} (blocks : Blocks first x) {i : Fin (blocks.boundaries + 1)}

private theorem incident_of_left_eq {g : Gap word} {j : Fin word.length}
    (same : gapLeft word g = markerPoint j) : GapIncident g j := by
  cases dir : goingRight word g.val
  · have eq := congrArg Fin.val (show g.succ = markerPoint j by simpa [gapLeft, dir] using same)
    exact Or.inl (Fin.ext (Nat.succ.inj eq))
  · have eq := congrArg Fin.val (show g.castSucc = markerPoint j by simpa [gapLeft, dir] using same)
    exact Or.inr (Fin.ext eq)

private theorem neighbors_of_same_left {a b : Gap word} (ne : a ≠ b)
    (same : gapLeft word a = gapLeft word b) :
    ∃ j : Fin word.length, (a = j.castSucc ∧ b = j.succ) ∨ (a = j.succ ∧ b = j.castSucc) := by
  have endpoints := congrArg Fin.val same
  cases da : goingRight word a.val <;> cases db : goingRight word b.val
  · simp only [gapLeft, da, db, Bool.false_eq_true, ↓reduceIte, Fin.val_succ] at endpoints
    exact (ne (Fin.ext (Nat.succ.inj endpoints))).elim
  · simp only [gapLeft, da, db, Bool.false_eq_true, ↓reduceIte, Fin.val_succ, Fin.val_castSucc] at endpoints
    let j : Fin word.length := ⟨a.val, by have hb := b.isLt; omega⟩
    exact ⟨j, Or.inl ⟨rfl, Fin.ext endpoints.symm⟩⟩
  · simp only [gapLeft, da, db, Bool.false_eq_true, ↓reduceIte, Fin.val_succ, Fin.val_castSucc] at endpoints
    let j : Fin word.length := ⟨b.val, by have ha := a.isLt; omega⟩
    exact ⟨j, Or.inr ⟨Fin.ext endpoints, rfl⟩⟩
  · simp only [gapLeft, da, db, ↓reduceIte, Fin.val_castSucc] at endpoints
    exact (ne (Fin.ext endpoints)).elim

private theorem marker_of_adjacent_same_left {j : Fin word.length}
    (same : gapLeft word j.castSucc = gapLeft word j.succ) :
    gapLeft word j.castSucc = markerPoint j := by
  cases travel : goingRight word j.val
  · simpa only [gapLeft, Fin.val_castSucc, travel, Bool.false_eq_true, ite_false] using
      (show j.castSucc.succ = markerPoint j from rfl)
  · have ends := congrArg Fin.val same
    cases next : goingRight word (j.val + 1) <;>
      simp only [gapLeft, Fin.val_castSucc, Fin.val_succ, travel, next,
        Bool.false_eq_true, ↓reduceIte] at ends <;> omega

private theorem height_comparison_at_births
    (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (clear : ConnectorsClear (drawWord x height)) (matched : matchingRays (drawWord x height) = true)
    {columns : Finset (Gap word)}
    (onlyTurns : ∀ k, RetainedCut columns k → (word.get k).switchWalls = false)
    {a b g : Gap word} (ha : a ∈ columns) (hb : b ∈ columns)
    (same : x (gapLeft word a) = x (gapLeft word b))
    (before : x (gapLeft word g) < x (gapLeft word a)) (after : x (gapLeft word a) < x (gapRight word g)) :
    (height (gapRun word g) < height (gapRun word a) ↔ height (gapRun word g) < height (gapRun word b)) := by
  by_cases eq : a = b
  · simp [eq]
  by_cases atRay : ∃ j : Fin word.length, (word.get j).switchWalls = true ∧ x (markerPoint j) = x (gapLeft word a)
  · obtain ⟨j, rayJ, xJ⟩ := atRay
    have through : InGap x (markerPoint j) g := ⟨xJ.symm ▸ before, xJ.symm ▸ after⟩
    have bornAbove {p : Gap word} (atJ : x (gapLeft word p) = x (markerPoint j)) :
        height (gapRun word g) > height (gapRun word p) := by
      have notStation : ¬ IsStation word (gapLeft word p) := fun station =>
        markerPoint_not_station ((switchWalls_eq_isRay j).symm.trans rayJ) (stations station atJ ▸ station)
      obtain ⟨k, point, ray⟩ := exists_ray_of_not_station notStation
      have incident := incident_of_left_eq point.symm
      have aligned := (congrArg x point).trans atJ
      have low := through_higher order injective matched ray
        (show InGap x (markerPoint k) g from ⟨aligned.symm ▸ through.1, aligned.symm ▸ through.2⟩)
      rcases incident with rfl | rfl
      · exact low
      · rwa [← ray_same_run k ray]
    have lowA := bornAbove xJ.symm
    have lowB := bornAbove (same.symm.trans xJ.symm)
    exact ⟨fun lt => (lt_asymm lt lowA).elim, fun lt => (lt_asymm lt lowB).elim⟩
  · have noRay (j : Fin word.length) (atJ : x (markerPoint j) = x (gapLeft word a)) :
        (word.get j).switchWalls = false :=
      Bool.eq_false_iff.mpr fun r => atRay ⟨j, r, atJ⟩
    have station := station_of_no_ray_at noRay rfl
    have samePoint := stations station same
    obtain ⟨j, adjacent⟩ := neighbors_of_same_left eq samePoint
    have atTurn : x (markerPoint j) = x (gapLeft word a) := by
      rcases adjacent with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact congrArg x (marker_of_adjacent_same_left samePoint).symm
      · exact congrArg x ((marker_of_adjacent_same_left samePoint.symm).symm.trans samePoint.symm)
    have through : InGap x (markerPoint j) g := ⟨atTurn.symm ▸ before, atTurn.symm ▸ after⟩
    rcases adjacent with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rcases height_outside_turn_of_through order injective stations clear (onlyTurns j ⟨ha, hb⟩) through with
        ⟨lo, hi⟩ | ⟨lo, hi⟩ <;> omega
    · rcases height_outside_turn_of_through order injective stations clear (onlyTurns j ⟨hb, ha⟩) through with
        ⟨lo, hi⟩ | ⟨lo, hi⟩ <;> omega

private theorem ray_port_on_right (order : WordDrawingOrder x height) {j : Fin word.length}
    (ray : (word.get j).switchWalls = true) {p : Gap word} (port : GapIncident p j)
    (here : gapLeft word p = markerPoint j) : p = rightTunnelColumn word j := by
  obtain ⟨leftEnd, _⟩ := adjacent_ray_gaps j ray
  have leftOrRight : p = leftTunnelColumn word j ∨ p = rightTunnelColumn word j := by
    cases dir : goingRight word j.val <;> simpa [GapIncident, leftTunnelColumn, rightTunnelColumn, dir, or_comm] using port
  refine leftOrRight.resolve_left ?_
  intro same
  have wide := order.gaps p
  rw [here, same, leftEnd] at wide
  exact Nat.lt_irrefl _ wide

private theorem ray_port_on_left (order : WordDrawingOrder x height) {j : Fin word.length}
    (ray : (word.get j).switchWalls = true) {p : Gap word} (port : GapIncident p j)
    (here : gapRight word p = markerPoint j) : p = leftTunnelColumn word j := by
  obtain ⟨_, rightEnd⟩ := adjacent_ray_gaps j ray
  have leftOrRight : p = leftTunnelColumn word j ∨ p = rightTunnelColumn word j := by
    cases dir : goingRight word j.val <;> simpa [GapIncident, leftTunnelColumn, rightTunnelColumn, dir, or_comm] using port
  refine leftOrRight.resolve_right ?_
  intro same
  have wide := order.gaps p
  rw [here, same, rightEnd] at wide
  exact Nat.lt_irrefl _ wide

/-- A sweep exposes each port if it lies beyond the retained turns on
the same folded side and at the same end of its gap. -/
theorem exists_turn_forest_with_ceilings_of_ports_clear_of_same_page_turns
    {columns : Finset (Gap word)} {leaves : Fin word.length → Prop}
    (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true)
    (onlyTurns : ∀ k, RetainedCut columns k → (word.get k).switchWalls = false)
    (notRetained : ∀ j, leaves j → ¬ RetainedCut columns j)
    {v : Nat} (phase : ∀ p ∈ columns, rightEndParity word p = v)
    (ceilings : Finset (Gap word))
    (maxHeight : ∀ g ∈ ceilings, ∀ a ∈ columns, a ∉ ceilings →
      height (gapRun word a) < height (gapRun word g))
    (ceilingsOverlap : ∀ a ∈ ceilings, ∀ b ∈ ceilings, a ≠ b → GapOverlap x a b)
    (ports : ∀ {j p k}, leaves j → p ∈ columns → GapIncident p j →
      RetainedCut columns k → j.val % 2 = k.val % 2 →
      (gapLeft word p = markerPoint j → x (markerPoint j) ≤ x (markerPoint k)) ∧
      (gapRight word p = markerPoint j → x (markerPoint k) ≤ x (markerPoint j))) :
    ∃ forest : TunnelForest (Gap word), TurnContainments x height columns leaves forest.inside ∧
      ∀ {g}, g ∈ ceilings → g ∈ columns → ∀ {a}, a ∈ columns →
        a ∉ ceilings → forest.inside a g := by
  have turnEndMem {k : Fin word.length} {p : Gap word}
      (kept : RetainedCut columns k) (endpt : p = turnInner word.get k ∨ p = turnOuter word.get k) :
      p ∈ columns := by
    rcases endpt with rfl | rfl
    · rcases turnInner_mem word.get k with h | h
      · exact h ▸ kept.1
      · exact h ▸ kept.2
    · rcases turnOuter_mem word.get k with h | h
      · exact h ▸ kept.1
      · exact h ▸ kept.2
  let left (g : Gap word) := x (gapLeft word g)
  let right (g : Gap word) := x (gapRight word g)
  let level (g : Gap word) := height (gapRun word g)
  let closing (p q : Gap word) :=
    ∃ k, RetainedCut columns k ∧ p = turnInner word.get k ∧ q = turnOuter word.get k ∧
      gapRight word p = markerPoint k ∧ gapRight word q = markerPoint k
  have clear := (simpleCenterline_drawWord_iff_of_order order injective stations).mp
    (geometryValid_of_check checked).1
  have closingEnd (p q) (pair : closing p q) : right p = right q := by
    obtain ⟨k, _, _, _, atP, atQ⟩ := pair
    exact congrArg x (atP.trans atQ.symm)
  have closingClear (p q) (pair : closing p q) (a : Gap word) (_ : a ∈ columns)
      (lo : left a < right p) (hi : right p < right a) : TurnSweep.Outside level p q a := by
    obtain ⟨k, hk, pEq, qEq, atP, _⟩ := pair
    have atK : right p = x (markerPoint k) := congrArg x atP
    have through : InGap x (markerPoint k) a := ⟨atK ▸ lo, atK ▸ hi⟩
    have apart := height_outside_turn_of_through order injective stations clear (onlyTurns k hk) through
    subst p
    subst q
    unfold TurnSweep.Outside level
    rcases turnInner_mem word.get k with u | u <;> rcases turnOuter_mem word.get k with v | v
    all_goals rw [u, v]
    all_goals rcases apart with ⟨a, b⟩ | ⟨a, b⟩ <;> omega
  obtain ⟨rank, rankInj, rankOverlap, leftLinks, rightLinks, rankMax⟩ :=
    TurnSweep.exists_rank_with_ceilings columns left right level closing ceilings maxHeight ceilingsOverlap
      (fun a _ => order.gaps a)
      (fun a _ b _ ne overlap eq => DiagramCut.gap_run_ne_of_overlap order.gaps ne overlap (injective eq))
      (fun _ ha _ hb eq _ _ before after =>
        height_comparison_at_births order injective stations clear (geometryValid_of_check checked).2 onlyTurns ha hb eq before after)
      closingEnd closingClear
  have turnStep {k : Fin word.length} (hk : RetainedCut columns k) :
      rank (turnInner word.get k) < rank (turnOuter word.get k) := by
    have turn := onlyTurns k hk
    have overlap := incident_gaps_overlap_of_turn order turn
    have inside : GapOverlap x (turnInner word.get k) (turnOuter word.get k) := by
      by_cases east : word[k.val] = .east
      · simpa [turnInner, turnOuter, east] using overlap.symm
      · simpa [turnInner, turnOuter, east] using overlap
    exact rankOverlap _ _ (turnEndMem hk (Or.inl rfl)) (turnEndMem hk (Or.inr rfl))
      inside (turn_height order turn)
  have mkClosing {k : Fin word.length} (hk : RetainedCut columns k)
      (endK : gapRight word (turnOuter word.get k) = markerPoint k) :
      closing (turnInner word.get k) (turnOuter word.get k) :=
    ⟨k, hk, rfl, rfl, inner_end_of_outer_right order (onlyTurns k hk) endK, endK⟩
  let forest : TunnelForest (Gap word) := {
    inside := fun a b => a ∈ columns ∧ b ∈ columns ∧ rank a < rank b
    irrefl := fun _ h => (Nat.lt_irrefl _ h.2.2)
    trans := fun ab bc => ⟨ab.1, bc.2.1, ab.2.2.trans bc.2.2⟩
    chain := by
      intro a b c ab ac
      rcases lt_trichotomy (rank b) (rank c) with lt | eq | gt
      · exact Or.inr (Or.inl ⟨ab.2.1, ac.2.1, lt⟩)
      · exact Or.inl (rankInj _ _ ab.2.1 ac.2.1 eq)
      · exact Or.inr (Or.inr ⟨ac.2.1, ab.2.1, gt⟩)
  }
  refine ⟨forest, ⟨fun ha hb overlap low => ⟨ha, hb, rankOverlap _ _ ha hb overlap low⟩,
      fun hk => ⟨turnEndMem hk (Or.inl rfl), turnEndMem hk (Or.inr rfl), turnStep hk⟩, ?_, ?_⟩,
    fun {_} selected hg {_} ha ne => ⟨ha, hg, rankMax selected hg ha ne⟩⟩
  · intro j k hj hk ne sameSide outside middle
    have turnJ := onlyTurns j hj
    have turnK := onlyTurns k hk
    have ji := turnEndMem hj (Or.inl rfl)
    have jo := turnEndMem hj (Or.inr rfl)
    have ki := turnEndMem hk (Or.inl rfl)
    have ko := turnEndMem hk (Or.inr rfl)
    refine ⟨ji, ki, ?_⟩
    by_contra! wrong
    have distinct : turnInner word.get j ≠ turnInner word.get k :=
      separate_turn_columns ne sameSide (Or.inl rfl) (Or.inl rfl)
    have lower : rank (turnInner word.get k) < rank (turnInner word.get j) :=
      lt_of_le_of_ne wrong (fun e => distinct (rankInj _ _ ki ji e).symm)
    have mid : rank (turnInner word.get j) < rank (turnOuter word.get k) := middle.2.2
    have outer : rank (turnOuter word.get k) < rank (turnOuter word.get j) := outside.2.2
    have ends := same_end_of_equal_right_end_parity
      (turnOuter_mem word.get j) (turnOuter_mem word.get k) sameSide ((phase _ jo).trans (phase _ ko).symm)
    have diffX : x (markerPoint j) ≠ x (markerPoint k) := fun eq =>
      ne (markerPoint_injective (stations (station_of_turn turnJ) eq))
    rcases ends with ⟨jEnd, kEnd⟩ | ⟨jEnd, kEnd⟩ <;>
      rcases lt_or_gt_of_ne diffX with lt | gt
    · have pairK : left (turnInner word.get k) = left (turnOuter word.get k) :=
        congrArg x ((inner_end_of_outer_left order turnK kEnd).trans kEnd.symm)
      have earlier : left (turnInner word.get j) < left (turnInner word.get k) := by
        dsimp [left]
        rwa [inner_end_of_outer_left order turnJ jEnd, inner_end_of_outer_left order turnK kEnd]
      have free := leftLinks _ _ _ ki ko ji pairK earlier
      unfold TurnSweep.Outside at free
      omega
    · have pairJ : left (turnInner word.get j) = left (turnOuter word.get j) :=
        congrArg x ((inner_end_of_outer_left order turnJ jEnd).trans jEnd.symm)
      have earlier : left (turnOuter word.get k) < left (turnInner word.get j) := by
        dsimp [left]
        rwa [kEnd, inner_end_of_outer_left order turnJ jEnd]
      have free := leftLinks _ _ _ ji jo ko pairJ earlier
      unfold TurnSweep.Outside at free
      omega
    · have later : right (turnInner word.get j) < right (turnOuter word.get k) := by
        dsimp [right]
        rwa [inner_end_of_outer_right order turnJ jEnd, kEnd]
      have free := rightLinks _ _ _ ji jo ko (mkClosing hj jEnd) later
      unfold TurnSweep.Outside at free
      omega
    · have later : right (turnInner word.get k) < right (turnInner word.get j) := by
        dsimp [right]
        rwa [inner_end_of_outer_right order turnK kEnd, inner_end_of_outer_right order turnJ jEnd]
      have free := rightLinks _ _ _ ki ko ji (mkClosing hk kEnd) later
      unfold TurnSweep.Outside at free
      omega
  · intro k p hk hp faces inside
    obtain ⟨j, leaving, port, side⟩ := faces
    have turn := onlyTurns k hk
    have belongs : j ≠ k := fun eq => notRetained j leaving (eq ▸ hk)
    have xi := turnEndMem hk (Or.inl rfl)
    have xo := turnEndMem hk (Or.inr rfl)
    have distinct : p ≠ turnInner word.get k := by
      obtain ⟨a, b, c, d⟩ := separated_cuts belongs side
      rcases port with rfl | rfl <;> rcases (turnInner_mem word.get k) with h | h <;> rw [h]
      · exact a
      · exact b
      · exact c
      · exact d
    refine ⟨hp, xi, ?_⟩
    by_contra! wrong
    have above := lt_of_le_of_ne wrong (fun eq => distinct (rankInj _ _ xi hp eq).symm)
    have below : rank p < rank (turnOuter word.get k) := inside.2.2
    have ends := same_end_of_equal_right_end_parity port (turnOuter_mem word.get k) side
      ((phase _ hp).trans (phase _ xo).symm)
    have different : x (markerPoint j) ≠ x (markerPoint k) := fun eq =>
      belongs (markerPoint_injective (stations (station_of_turn turn) eq.symm)).symm
    have boundaries := ports leaving hp port hk side
    rcases ends with ⟨pEnd, kEnd⟩ | ⟨pEnd, kEnd⟩
    · have before := boundaries.1 pEnd
      have earlier : left p < left (turnInner word.get k) := by
        dsimp [left]
        rw [pEnd, inner_end_of_outer_left order turn kEnd]
        exact lt_of_le_of_ne before different
      have pairK : left (turnInner word.get k) = left (turnOuter word.get k) :=
        congrArg x ((inner_end_of_outer_left order turn kEnd).trans kEnd.symm)
      have free := leftLinks _ _ _ xi xo hp pairK earlier
      unfold TurnSweep.Outside at free
      omega
    · have after := boundaries.2 pEnd
      have later : right (turnInner word.get k) < right p := by
        dsimp [right]
        rw [pEnd, inner_end_of_outer_right order turn kEnd]
        exact lt_of_le_of_ne after different.symm
      have free := rightLinks _ _ _ xi xo hp (mkClosing hk kEnd) later
      unfold TurnSweep.Outside at free
      omega

/-- Sweep a turn component with an optional enclosing tunnel. -/
theorem exists_turn_forest_of_ports_clear_of_same_page_turns
    {columns : Finset (Gap word)} {leaves : Fin word.length → Prop}
    (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true)
    (onlyTurns : ∀ k, RetainedCut columns k → (word.get k).switchWalls = false)
    (notRetained : ∀ j, leaves j → ¬ RetainedCut columns j)
    {v : Nat} (phase : ∀ p ∈ columns, rightEndParity word p = v)
    (maximum : Option (Gap word))
    (maxHeight : ∀ {g}, maximum = some g → ∀ a ∈ columns, a ≠ g →
      height (gapRun word a) < height (gapRun word g))
    (ports : ∀ {j p k}, leaves j → p ∈ columns → GapIncident p j →
      RetainedCut columns k → j.val % 2 = k.val % 2 →
      (gapLeft word p = markerPoint j → x (markerPoint j) ≤ x (markerPoint k)) ∧
      (gapRight word p = markerPoint j → x (markerPoint k) ≤ x (markerPoint j))) :
    ∃ forest : TunnelForest (Gap word), TurnContainments x height columns leaves forest.inside ∧
      ∀ {g}, maximum = some g → g ∈ columns → ∀ {a}, a ∈ columns → a ≠ g → forest.inside a g := by
  let ceilings : Finset (Gap word) := maximum.elim ∅ fun g => {g}
  have mem {g : Gap word} : g ∈ ceilings ↔ maximum = some g := by
    cases maximum <;> simp [ceilings, eq_comm]
  have private_iff {a g : Gap word} (hg : maximum = some g) : a ∉ ceilings ↔ a ≠ g := by
    rw [mem, hg, Option.some_inj, eq_comm]
  obtain ⟨forest, contains, above⟩ :=
    exists_turn_forest_with_ceilings_of_ports_clear_of_same_page_turns order injective
      (fun {_ _} => stations) checked onlyTurns notRetained phase ceilings
      (fun _ hg a ha apart => maxHeight (mem.mp hg) a ha ((private_iff (mem.mp hg)).mp apart))
      (fun _ ha _ hb ne => (ne (Option.some.inj ((mem.mp ha).symm.trans (mem.mp hb)))).elim) ports
  exact ⟨forest, contains, fun {_} hg gm {_} am ne => above (mem.mpr hg) gm am ((private_iff hg).mpr ne)⟩

/-- Span endpoints place the ports beyond every retained turn on their page. -/
theorem exists_turn_forest_of_ports_at_span_ends_with_maximum
    {columns : Finset (Gap word)} {leaves : Fin word.length → Prop}
    (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true)
    (onlyTurns : ∀ k, RetainedCut columns k → (word.get k).switchWalls = false)
    (notRetained : ∀ j, leaves j → ¬ RetainedCut columns j)
    {v : Nat} (phase : ∀ p ∈ columns, rightEndParity word p = v)
    (maximum : Option (Gap word))
    (maxHeight : ∀ {g}, maximum = some g → ∀ a ∈ columns, a ≠ g →
      height (gapRun word a) < height (gapRun word g))
    (ports : ∀ {j p}, leaves j → p ∈ columns → GapIncident p j →
      (gapLeft word p = markerPoint j → ∀ q ∈ columns, x (markerPoint j) ≤ x (gapLeft word q)) ∧
      (gapRight word p = markerPoint j → ∀ q ∈ columns, x (gapRight word q) ≤ x (markerPoint j))) :
    ∃ forest : TunnelForest (Gap word), TurnContainments x height columns leaves forest.inside ∧
      ∀ {g}, maximum = some g → g ∈ columns → ∀ {a}, a ∈ columns → a ≠ g → forest.inside a g := by
  apply exists_turn_forest_of_ports_clear_of_same_page_turns order injective stations checked
    onlyTurns notRetained phase maximum maxHeight
  intro j p k leaving hp port kept _
  have endpoints := marker_at_end_of_incident_gap (x := x) (show GapIncident k.castSucc k from Or.inl rfl)
  have across := order.gaps k.castSucc
  obtain ⟨pLeft, pRight⟩ := ports leaving hp port
  constructor
  · intro atLeft
    have before := pLeft atLeft _ kept.1
    rcases endpoints with lo | hi <;> omega
  · intro atRight
    have after := pRight atRight _ kept.1
    rcases endpoints with lo | hi <;> omega

/-- A sweep gives a containment forest for turn-only columns with
uniform folded sides and ports at the ends of their combined span. -/
theorem exists_turn_forest_of_ports_at_span_ends
    {columns : Finset (Gap word)} {leaves : Fin word.length → Prop}
    (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true)
    (onlyTurns : ∀ k, RetainedCut columns k → (word.get k).switchWalls = false)
    (notRetained : ∀ j, leaves j → ¬ RetainedCut columns j)
    {v : Nat} (phase : ∀ p ∈ columns, rightEndParity word p = v)
    (ports : ∀ {j p}, leaves j → p ∈ columns → GapIncident p j →
      (gapLeft word p = markerPoint j → ∀ q ∈ columns, x (markerPoint j) ≤ x (gapLeft word q)) ∧
      (gapRight word p = markerPoint j → ∀ q ∈ columns, x (gapRight word q) ≤ x (markerPoint j))) :
    ∃ forest : TunnelForest (Gap word), TurnContainments x height columns leaves forest.inside := by
  obtain ⟨forest, containment, _⟩ := exists_turn_forest_of_ports_at_span_ends_with_maximum
    order injective stations checked onlyTurns notRetained phase none (by intro g h; contradiction) ports
  exact ⟨forest, containment⟩

/-- A turn-only component admits a containment forest. Its joining
rays occur at the ends of the span by the separator property. -/
theorem Blocks.exists_turn_forest_of_internal_turns_with_maximum
    (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true) (onlyTurns : blocks.InternalTurns i)
    (maximum : Option (Gap word))
    (maxHeight : ∀ {g}, maximum = some g → ∀ a ∈ blocks.columns i, a ≠ g →
      height (gapRun word a) < height (gapRun word g)) :
    ∃ forest : TunnelForest (Gap word), blocks.TurnContainments height i forest.inside ∧
      ∀ {g}, maximum = some g → g ∈ blocks.columns i →
        ∀ {a}, a ∈ blocks.columns i → a ≠ g → forest.inside a g := by
  obtain ⟨v, phase⟩ := blocks.exists_right_end_parity onlyTurns order injective stations checked
  refine exists_turn_forest_of_ports_at_span_ends_with_maximum order injective stations checked onlyTurns
    (fun _ crosses kept => crosses ((blocks.mem_columns.mp kept.1).symm.trans (blocks.mem_columns.mp kept.2)))
    phase maximum maxHeight ?_
  intro j p crosses hp incident
  obtain ⟨ray, _, k, leftIndex, rightIndex, _⟩ := blocks.atBoundary j crosses
  obtain ⟨leftEnd, rightEnd⟩ := adjacent_ray_gaps j ray
  constructor
  · intro here q hq
    have e := ray_port_on_right order ray incident here
    have idx : blocks.index (leftTunnelColumn word j) < blocks.index q := by
      rw [leftIndex, ← (blocks.mem_columns.mp hq), blocks.mem_columns.mp hp, e, rightIndex]
      exact Nat.lt_succ_self _
    simpa only [leftEnd] using blocks.geometricOrder idx
  · intro here q hq
    have e := ray_port_on_left order ray incident here
    have idx : blocks.index q < blocks.index (rightTunnelColumn word j) := by
      rw [rightIndex, ← (blocks.mem_columns.mp hq), blocks.mem_columns.mp hp, e, leftIndex]
      exact Nat.lt_succ_self _
    simpa only [rightEnd] using blocks.geometricOrder idx

/-- A turn-only component admits a containment forest. Its joining
rays occur at the ends of the span by the separator property. -/
theorem Blocks.exists_turn_forest_of_internal_turns
    (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true) (onlyTurns : blocks.InternalTurns i) :
    ∃ forest : TunnelForest (Gap word), blocks.TurnContainments height i forest.inside := by
  obtain ⟨forest, containment, _⟩ := blocks.exists_turn_forest_of_internal_turns_with_maximum
    order injective stations checked onlyTurns none (by intro g h; contradiction)
  exact ⟨forest, containment⟩

/-- Turn-only children can expose their ports when the ports bound
the span and all right endpoints have the same folded side. -/
theorem _root_.MapFolding.RayFaceAccounting.CoveredCeilingChain.exists_turn_child_order_of_port_bounds
    {order : WordDrawingOrder x height} {injective : Function.Injective height}
    {g : Gap word} {m : Nat} (chain : CoveredCeilingChain order injective g m)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true)
    (opposite : ∀ l r : Fin m, l.val + 1 = r.val → (chain.ray l).val.val % 2 ≠ (chain.ray r).val.val % 2)
    (t : Fin (m + 1)) {parity : Nat}
    (phase : ∀ p, chain.Owns t p → rightEndParity word p = parity)
    (bounds : ∀ {j p}, chain.Leaves t j → chain.Owns t p → GapIncident p j →
      (gapLeft word p = markerPoint j → ∀ q, chain.Owns t q → x (markerPoint j) ≤ x (gapLeft word q)) ∧
      (gapRight word p = markerPoint j → ∀ q, chain.Owns t q → x (gapRight word q) ≤ x (markerPoint j)))
    (onlyTurns : ∀ j : Fin word.length, chain.Owns t j.castSucc → chain.Owns t j.succ →
      (word.get j).switchWalls = false) :
    Nonempty ((chain.partition first stations checked opposite).ChildOrder height t) := by
  let part := (chain.partition first stations checked opposite).part t
  have mem {p : Gap word} : p ∈ part ↔ chain.Owns t p :=
    chain.mem_partition_part stations checked opposite
  have turns (j : Fin word.length) (kept : RetainedCut part j) : (word.get j).switchWalls = false :=
    onlyTurns j (mem.mp kept.1) (mem.mp kept.2)
  have notRetained (j : Fin word.length) (leaving : chain.Leaves t j) (kept : RetainedCut part j) : False :=
    leaving.elim (fun h => h.2 (mem.mp kept.2)) (fun h => h.2 (mem.mp kept.1))
  obtain ⟨forest, h⟩ := exists_turn_forest_of_ports_at_span_ends order injective stations checked
    turns notRetained (fun p member => phase p (mem.mp member)) (by
      intro j p leaving member incident
      have ends := bounds leaving (mem.mp member) incident
      exact ⟨fun atPort q hq => ends.1 atPort q (mem.mp hq),
        fun atPort q hq => ends.2 atPort q (mem.mp hq)⟩)
  obtain ⟨walls, contains, exposed⟩ := h.exists_wall_order (first := first) turns notRetained
  refine ⟨⟨walls, contains, ?_⟩⟩
  intro j out p member incident a
  have leaving : chain.Leaves t j := by
    rcases incident with rfl | rfl
    · exact Or.inl ⟨mem.mp member, fun h => out ⟨member, mem.mpr h⟩⟩
    · exact Or.inr ⟨mem.mp member, fun h => out ⟨mem.mpr h, member⟩⟩
  exact exposed j leaving incident member a

/-- A turn-only interior child with opposite facing contacts has a
local order exposing all its joining walls. -/
theorem _root_.MapFolding.RayFaceAccounting.CoveredCeilingChain.exists_interior_child_order_of_internal_turns
    {order : WordDrawingOrder x height} {injective : Function.Injective height}
    {g : Gap word} {m : Nat} (chain : CoveredCeilingChain order injective g m)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true)
    (opposite : ∀ l r : Fin m, l.val + 1 = r.val → (chain.ray l).val.val % 2 ≠ (chain.ray r).val.val % 2)
    (l r : Fin m) (next : l.val + 1 = r.val)
    (onlyTurns : ∀ j : Fin word.length, chain.Owns l.succ j.castSucc → chain.Owns l.succ j.succ →
      (word.get j).switchWalls = false) :
    Nonempty ((chain.partition first stations checked opposite).ChildOrder height l.succ) := by
  have after : 0 < l.succ.val := Nat.zero_lt_succ _
  have before : l.succ.val < m := by change l.val + 1 < m; rw [next]; exact r.isLt
  exact chain.exists_turn_child_order_of_port_bounds stations checked opposite l.succ
    (CoveredCeilingChain.right_end_parity_of_turn_only_interior_child chain stations checked l r (Fin.ext next)
      onlyTurns (opposite l r next))
    (fun leaving own _ => by
      obtain ⟨_, ray, _, _⟩ := chain.interior_exit_at_contact stations checked after before leaving
      exact chain.port_bounds_of_leaving_ray checked own ray leaving)
    onlyTurns

private theorem parity_at_gap_ends (p : Gap word) :
    (gapLeft word p).val % 2 = rightEndParity word p ∧
    (gapRight word p).val % 2 ≠ rightEndParity word p ∧ rightEndParity word p < 2 := by
  cases dir : goingRight word p.val <;> simp [rightEndParity,gapLeft,gapRight,dir] <;> omega

private theorem right_end_parity_eq_of_child_exits
    {order : WordDrawingOrder x height} {injective : Function.Injective height}
    {g : Gap word} {m : Nat} (chain : CoveredCeilingChain order injective g m) (t : Fin (m + 1))
    (onlyTurns : ∀ j : Fin word.length, chain.Owns t j.castSucc → chain.Owns t j.succ →
      (word.get j).switchWalls = false)
    {phase : Nat}
    (atPort : ∀ {j p}, chain.Leaves t j → chain.Owns t p → GapIncident p j →
      rightEndParity word p = phase)
    {r : Gap word} (anchor : chain.Owns t r) (read : rightEndParity word r = phase) :
    ∀ p, chain.Owns t p → rightEndParity word p = phase := by
  classical
  let state (p : Gap word) := if chain.Owns t p then rightEndParity word p else phase
  have step (j : Fin word.length) : state j.castSucc = state j.succ := by
    by_cases before : chain.Owns t j.castSucc <;> by_cases after : chain.Owns t j.succ
    · simpa only [state, ite_eq_left before, ite_eq_left after] using rightEndParity_eq_of_turn (onlyTurns j before after)
    · simpa only [state, ite_eq_left before, ite_eq_right after] using atPort (Or.inl ⟨before,after⟩) before (Or.inl rfl)
    · simpa only [state, ite_eq_right before, ite_eq_left after] using (atPort (Or.inr ⟨after,before⟩) after (Or.inr rfl)).symm
    · simp [state,before,after]
  have same (p : Gap word) : state 0 = state p := by
    induction p using Fin.induction with
    | zero => rfl
    | succ j ih => exact ih.trans (step j)
  intro p own
  simpa [state, own, anchor, read] using (same p).symm.trans (same r)

private theorem span_sides_of_turn_child_with_one_exit_side
    {order : WordDrawingOrder x height} {injective : Function.Injective height}
    {g : Gap word} {m : Nat} (chain : CoveredCeilingChain order injective g m)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true)
    (t : Fin (m + 1)) (rightSide : Bool)
    (onlyTurns : ∀ j : Fin word.length, chain.Owns t j.castSucc → chain.Owns t j.succ →
      (word.get j).switchWalls = false)
    (sameSide : ∀ {j p}, chain.Leaves t j → chain.Owns t p → GapIncident p j →
      if rightSide then x (gapRight word p) = (chain.component t).val.val.spanRight
      else x (gapLeft word p) = (chain.component t).val.val.spanLeft) :
    (chain.component t).val.val.ofBelowHeight.SpanSidesOpposite := by
  let child := (chain.component t).val.val.ofBelowHeight
  obtain ⟨left, underLeft, atLeft⟩ := child.spanLeft_attained
  obtain ⟨p, rfl⟩ := (gapSegment_bijective order injective).2 left
  obtain ⟨right, underRight, atRight⟩ := child.spanRight_attained
  obtain ⟨q, rfl⟩ := (gapSegment_bijective order injective).2 right
  change x (gapLeft word p) = child.spanLeft at atLeft
  change x (gapRight word q) = child.spanRight at atRight
  have left : x (gapLeft word p) = (chain.component t).val.val.spanLeft :=
    atLeft.trans (spans_ofBelowHeight _).1
  have right : x (gapRight word q) = (chain.component t).val.val.spanRight :=
    atRight.trans (spans_ofBelowHeight _).2
  have coincides := @RayStationStack.coincident_point_parity _ _ _ order injective stations checked
  have phases : rightEndParity word p = rightEndParity word q := by
    cases dir : rightSide
    · apply (right_end_parity_eq_of_child_exits chain t onlyTurns ?_ underLeft rfl q underRight).symm
      intro j r leaves own inc
      have edge : x (gapLeft word r) = (chain.component t).val.val.spanLeft := by simpa [dir] using sameSide leaves own inc
      simpa only [(parity_at_gap_ends r).1, (parity_at_gap_ends p).1] using coincides (edge.trans left.symm)
    · apply right_end_parity_eq_of_child_exits chain t onlyTurns ?_ underRight rfl p underLeft
      intro j r leaves own inc
      have edge : x (gapRight word r) = (chain.component t).val.val.spanRight := by simpa [dir] using sameSide leaves own inc
      have equal := coincides (edge.trans right.symm)
      have rp := parity_at_gap_ends r
      have qp := parity_at_gap_ends q
      omega
  intro a b lo hi
  have aSide := coincides (lo.trans atLeft.symm)
  have bSide := coincides (hi.trans atRight.symm)
  have pSide := parity_at_gap_ends p
  have qSide := parity_at_gap_ends q
  omega

/-- A turn-only child with opposite span sides has an exposed order if
its leaving turns attach at the span endpoints. Leaving rays already
attach at those endpoints. -/
theorem _root_.MapFolding.RayFaceAccounting.CoveredCeilingChain.exists_turn_child_order_of_span_sides
    {order : WordDrawingOrder x height} {injective : Function.Injective height}
    {g : Gap word} {m : Nat} (chain : CoveredCeilingChain order injective g m)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true)
    (opposite : ∀ l r : Fin m, l.val + 1 = r.val → (chain.ray l).val.val % 2 ≠ (chain.ray r).val.val % 2)
    (t : Fin (m + 1)) (sides : (chain.component t).val.val.ofBelowHeight.SpanSidesOpposite)
    (onlyTurns : ∀ j : Fin word.length, chain.Owns t j.castSucc → chain.Owns t j.succ →
      (word.get j).switchWalls = false)
    (turnPorts : ∀ {j p}, chain.Leaves t j → chain.Owns t p → GapIncident p j →
      (word.get j).switchWalls = false →
      (x (gapLeft word p) = x (markerPoint j) →
        x (gapLeft word p) = (chain.component t).val.val.spanLeft) ∧
      (x (gapRight word p) = x (markerPoint j) →
        x (gapRight word p) = (chain.component t).val.val.spanRight)) :
    Nonempty ((chain.partition first stations checked opposite).ChildOrder height t) := by
  let child := (chain.component t).val.val.ofBelowHeight
  obtain ⟨s, under, edge⟩ := child.spanRight_attained
  obtain ⟨r, rfl⟩ := (gapSegment_bijective order injective).2 s
  change x (gapRight word r) = child.spanRight at edge
  let phase := rightEndParity word r
  have portEnds {j p} (leaving : chain.Leaves t j) (own : chain.Owns t p)
      (incident : GapIncident p j) :
      (x (gapLeft word p) = x (markerPoint j) → x (gapLeft word p) = child.spanLeft) ∧
      (x (gapRight word p) = x (markerPoint j) → x (gapRight word p) = child.spanRight) := by
    simp only [child, (spans_ofBelowHeight _).1, (spans_ofBelowHeight _).2]
    cases lab : (word.get j).switchWalls
    · exact turnPorts leaving own incident lab
    · exact chain.owned_gap_end_at_leaving_ray checked own lab leaving
  have atPort {j p} (leaving : chain.Leaves t j) (own : chain.Owns t p)
      (incident : GapIncident p j) : rightEndParity word p = phase := by
    have edges := portEnds leaving own incident
    rcases incident_end incident with left | right
    · have distinct := sides _ _ (edges.1 (congrArg x left)) edge
      have pp := parity_at_gap_ends p
      have rp := parity_at_gap_ends r
      dsimp [phase]
      omega
    · have equal := RayStationStack.coincident_point_parity order injective stations checked
        ((edges.2 (congrArg x right)).trans edge.symm)
      have pp := parity_at_gap_ends p
      have rp := parity_at_gap_ends r
      dsimp [phase]
      omega
  refine chain.exists_turn_child_order_of_port_bounds stations checked opposite t
    (right_end_parity_eq_of_child_exits chain t onlyTurns atPort under rfl) ?_ onlyTurns
  intro j p leaving own incident
  have edges := portEnds leaving own incident
  exact ⟨fun left q hq => (congrArg x left).symm.trans_le
      ((edges.1 (congrArg x left)).trans_le (span_bounds hq).1),
    fun right q hq => (span_bounds hq).2.trans_eq
      ((edges.2 (congrArg x right)).symm.trans (congrArg x right))⟩

/-- A covered ceiling with turn-only interior children and no
retained cuts in its end children has a spanning-port certificate
when both word ends belong to one child. -/
noncomputable def Blocks.SpanningCoveredCeiling.of_turn_only_interior_children
    {order : WordDrawingOrder x height} {injective : Function.Injective height}
    {g : Gap word} {m : Nat} (chain : CoveredCeilingChain order injective g m)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true) (covered : GapCovered x height g)
    (columns : blocks.columns i = insert g chain.lowerColumns)
    (turns : ∀ j, IncidentCut chain.lowerColumns g j → 0 < m →
      (x (markerPoint j) = x (gapLeft word g) →
        x (gapRight word (portColumn g j)) = (chain.component 0).val.val.spanRight) ∧
      (x (markerPoint j) = x (gapRight word g) →
        x (gapLeft word (portColumn g j)) = (chain.component (Fin.last m)).val.val.spanLeft))
    (exterior : blocks.LowerPortsSpan chain i)
    (onlyTurns : ∀ t (j : Fin word.length), chain.Owns t j.castSucc → chain.Owns t j.succ →
      (word.get j).switchWalls = false)
    (noEndCuts : ∀ t : Fin (m + 1), (t = 0 ∨ t = Fin.last m) →
      ∀ j : Fin word.length, ¬ (chain.Owns t j.castSucc ∧ chain.Owns t j.succ))
    {u : Fin (m + 1)} (start : chain.Owns u 0) (finish : chain.Owns u (Fin.last word.length)) :
    blocks.SpanningCoveredCeiling i order injective stations checked := by
  have opposite := blocks.opposite_contacts_of_turn_only_children_with_word_ends_in_child
    chain stations checked covered columns onlyTurns start finish
  refine ⟨g, m, chain, covered, columns, opposite, turns, exterior, fun t => Classical.choice ?_⟩
  by_cases endChild : t = 0 ∨ t = Fin.last m
  · exact chain.child_order_of_no_retained_cuts first stations checked opposite t (noEndCuts t endChild)
  · push Not at endChild
    have after : 0 < t.val := Nat.pos_of_ne_zero (fun eq => endChild.1 (Fin.ext eq))
    have before : t.val < m := lt_of_le_of_ne (Nat.le_of_lt_succ t.isLt) (fun eq => endChild.2 (Fin.ext eq))
    let l : Fin m := ⟨t.val - 1, by omega⟩
    let r : Fin m := ⟨t.val, before⟩
    have index : l.succ = t := Fin.ext (by change t.val - 1 + 1 = t.val; omega)
    have next : l.val + 1 = r.val := congrArg Fin.val index
    rw [← index]
    exact chain.exists_interior_child_order_of_internal_turns stations checked opposite l r next (onlyTurns l.succ)

/-- Nonterminal ports supply the required spans when no cuts are
retained in the end children. -/
noncomputable def Blocks.SpanningCoveredCeiling.of_nonterminal_ports_and_turn_only_children
    {order : WordDrawingOrder x height} {injective : Function.Injective height}
    {g : Gap word} {m : Nat} (chain : CoveredCeilingChain order injective g m)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true) (covered : GapCovered x height g)
    (columns : blocks.columns i = insert g chain.lowerColumns) (nonempty : 0 < m)
    (turnPorts : ∀ j, IncidentCut chain.lowerColumns g j →
      portColumn g j ≠ 0 ∧ portColumn g j ≠ Fin.last word.length)
    (exterior : blocks.LowerPortsNonterminal chain i)
    (onlyTurns : ∀ t (j : Fin word.length), chain.Owns t j.castSucc → chain.Owns t j.succ →
      (word.get j).switchWalls = false)
    (noEndCuts : ∀ t : Fin (m + 1), (t = 0 ∨ t = Fin.last m) →
      ∀ j : Fin word.length, ¬ (chain.Owns t j.castSucc ∧ chain.Owns t j.succ))
    {u : Fin (m + 1)} (start : chain.Owns u 0) (finish : chain.Owns u (Fin.last word.length)) :
    blocks.SpanningCoveredCeiling i order injective stations checked :=
  Blocks.SpanningCoveredCeiling.of_turn_only_interior_children blocks chain stations checked covered columns
    (fun j inc pos => chain.nonterminal_turn_port_reaches_contact_of_no_end_cuts stations checked noEndCuts inc pos
      (turnPorts j inc).1 (turnPorts j inc).2)
    (blocks.lowerPortsSpan_of_no_retained_end_cuts chain stations checked columns nonempty noEndCuts exterior)
    onlyTurns noEndCuts start finish

private theorem Blocks.ceiling_turn_spans_child
    {order : WordDrawingOrder x height} {injective : Function.Injective height}
    {g : Gap word} {m : Nat} (chain : CoveredCeilingChain order injective g m)
    (checked : check (drawWord x height) = true)
    (columns : blocks.columns i = insert g chain.lowerColumns)
    (turnSpans : ∀ j, IncidentCut chain.lowerColumns g j → ∃ t, chain.Spans t (portColumn g j))
    {t : Fin (m + 1)} {j : Fin word.length} {p : Gap word}
    (leaving : chain.Leaves t j) (own : chain.Owns t p) (incident : GapIncident p j)
    (turn : (word.get j).switchWalls = false) : chain.Spans t p := by
  have inside : p ∈ blocks.columns i :=
    columns.symm ▸ Finset.mem_insert_of_mem (chain.mem_lowerColumns.mpr ⟨t, own⟩)
  have same := blocks.overlaps (RayStationStack.incident_gaps_overlap_of_turn order turn)
  have kept : RetainedCut (blocks.columns i) j := by
    rcases incident with rfl | rfl
    · exact ⟨inside, blocks.mem_columns.mpr ((blocks.mem_columns.mp inside).trans same)⟩
    · exact ⟨blocks.mem_columns.mpr ((blocks.mem_columns.mp inside).trans same.symm), inside⟩
  have leavesTurn : ¬ (chain.Owns t j.castSucc ∧ chain.Owns t j.succ) :=
    fun both => leaving.elim (fun h => h.2 both.2) (fun h => h.2 both.1)
  obtain ⟨atCeiling, port⟩ := chain.turn_incident_to_cut_free_child checked own incident turn
    (columns ▸ kept) leavesTurn
  obtain ⟨v, spanning⟩ := turnSpans j atCeiling
  rw [port] at spanning
  exact chain.owns_unique checked spanning.1 own ▸ spanning

/-- A turn-only end child has opposite span sides when its exterior ports
and the ports that attach to the ceiling span their children. -/
theorem Blocks.end_child_span_sides_of_spanning_ports
    {order : WordDrawingOrder x height} {injective : Function.Injective height}
    {g : Gap word} {m : Nat} (chain : CoveredCeilingChain order injective g m)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true) (covered : GapCovered x height g)
    (columns : blocks.columns i = insert g chain.lowerColumns)
    (turnSpans : ∀ j, IncidentCut chain.lowerColumns g j → ∃ t, chain.Spans t (portColumn g j))
    (exterior : blocks.LowerPortsSpan chain i)
    {t : Fin (m + 1)} (atEnd : t = 0 ∨ t = Fin.last m)
    (onlyTurns : ∀ j : Fin word.length, chain.Owns t j.castSucc → chain.Owns t j.succ →
      (word.get j).switchWalls = false) :
    (chain.component t).val.val.ofBelowHeight.SpanSidesOpposite := by
  have childMem {t : Fin (m + 1)} {p : Gap word} (own : chain.Owns t p) : p ∈ blocks.columns i :=
    columns.symm ▸ Finset.mem_insert_of_mem (chain.mem_lowerColumns.mpr ⟨t, own⟩)
  have within {p : Gap word} (inside : p ∈ blocks.columns i) :
      (gapSegment order injective p).Within (gapSegment order injective g) := by
    rcases Finset.mem_insert.mp (columns ▸ inside) with rfl | lower
    · exact Within.refl _
    · exact ((chain.mem_lowerColumns_iff_within checked).mp lower).2
  have leftIncident (j : Fin word.length) : GapIncident (leftTunnelColumn word j) j := by
    cases dir : goingRight word j.val <;> simp [GapIncident,leftTunnelColumn,dir]
  have rightIncident (j : Fin word.length) : GapIncident (rightTunnelColumn word j) j := by
    cases dir : goingRight word j.val <;> simp [GapIncident,rightTunnelColumn,dir]
  have samePort {t j p q} (leaving : chain.Leaves t j) (pOwn : chain.Owns t p) (qOwn : chain.Owns t q)
      (pAt : GapIncident p j) (qAt : GapIncident q j) : p = q := by
    rcases pAt with rfl | rfl <;> rcases qAt with rfl | rfl
    · rfl
    · exact (leaving.elim (fun h => h.2 qOwn) (fun h => h.2 pOwn)).elim
    · exact (leaving.elim (fun h => h.2 pOwn) (fun h => h.2 qOwn)).elim
    · rfl
  have spanEnds := chain.span_eq_child_ends checked covered
  have exitLeft {j} (ray : (word.get j).switchWalls = true)
      (own : chain.Owns 0 (rightTunnelColumn word j))
      (atBoundary : (chain.component 0).val.val.spanLeft = x (markerPoint j)) :
      ∃ p, chain.Spans 0 p := by
    obtain ⟨endLeft, startRight⟩ := adjacent_ray_gaps j ray
    have outside : leftTunnelColumn word j ∉ blocks.columns i := by
      intro pm
      have bound := (span_bounds (within pm)).1
      change (gapSegment order injective g).spanLeft ≤ x (gapLeft word (leftTunnelColumn word j)) at bound
      have width := order.gaps (leftTunnelColumn word j)
      rw [endLeft, ← atBoundary, ← spanEnds.1] at width
      exact width.not_ge bound
    have inside := (blocks.mem_columns.mp (childMem own)).symm
    have dif : blocks.index (leftTunnelColumn word j) ≠ blocks.index (rightTunnelColumn word j) :=
      fun eq => outside (blocks.mem_columns.mpr (eq.trans inside).symm)
    have cross : blocks.index j.castSucc ≠ blocks.index j.succ := by
      cases dir : goingRight word j.val <;> simpa [leftTunnelColumn,rightTunnelColumn,dir,ne_comm] using dif
    obtain ⟨v, span⟩ := exterior cross (chain.mem_lowerColumns.mpr ⟨0, own⟩)
      (Or.inl ⟨inside, congrArg x startRight⟩)
    exact ⟨_,chain.owns_unique checked span.1 own ▸ span⟩
  have exitRight {j} (ray : (word.get j).switchWalls = true)
      (own : chain.Owns (Fin.last m) (leftTunnelColumn word j))
      (atBoundary : (chain.component (Fin.last m)).val.val.spanRight = x (markerPoint j)) :
      ∃ p, chain.Spans (Fin.last m) p := by
    obtain ⟨endLeft, startRight⟩ := adjacent_ray_gaps j ray
    have outside : rightTunnelColumn word j ∉ blocks.columns i := by
      intro pm
      have bound := (span_bounds (within pm)).2
      change x (gapRight word (rightTunnelColumn word j)) ≤ (gapSegment order injective g).spanRight at bound
      have width := order.gaps (rightTunnelColumn word j)
      rw [startRight, ← atBoundary, ← spanEnds.2] at width
      exact width.not_ge bound
    have inside := (blocks.mem_columns.mp (childMem own)).symm
    have dif : blocks.index (leftTunnelColumn word j) ≠ blocks.index (rightTunnelColumn word j) :=
      fun eq => outside (blocks.mem_columns.mpr (eq.symm.trans inside).symm)
    have cross : blocks.index j.castSucc ≠ blocks.index j.succ := by
      cases dir : goingRight word j.val <;> simpa [leftTunnelColumn,rightTunnelColumn,dir,ne_comm] using dif
    obtain ⟨v, span⟩ := exterior cross (chain.mem_lowerColumns.mpr ⟨Fin.last m, own⟩)
      (Or.inr ⟨inside, congrArg x endLeft⟩)
    exact ⟨_,chain.owns_unique checked span.1 own ▸ span⟩
  by_cases spans : ∃ p, chain.Spans t p
  · obtain ⟨p, _, left, right⟩ := spans
    intro a b lo hi
    have coincide := @RayStationStack.coincident_point_parity _ _ _ order injective stations checked
    rw [coincide (lo.trans ((spans_ofBelowHeight _).1.trans left.symm)),
      coincide (hi.trans ((spans_ofBelowHeight _).2.trans right.symm))]
    exact Ne.symm ((parity_at_gap_ends p).1 ▸ (parity_at_gap_ends p).2.1)
  have isRay {j p} (leaving : chain.Leaves t j) (own : chain.Owns t p) (incident : GapIncident p j) :
      (word.get j).switchWalls = true := by
    cases lab : (word.get j).switchWalls
    · exact (spans ⟨p,blocks.ceiling_turn_spans_child chain checked columns turnSpans leaving own incident lab⟩).elim
    · rfl
  rcases atEnd with rfl | rfl
  · apply span_sides_of_turn_child_with_one_exit_side chain stations checked 0 true onlyTurns
    intro j p leaving own incident
    have ray := isRay leaving own incident
    rcases (chain.ray_leaves_iff checked ray).mp leaving with ⟨right, edge⟩ | ⟨left, edge⟩
    · exact (spans (exitLeft ray right edge)).elim
    · rw [samePort leaving own left incident (leftIncident j)]
      exact (congrArg x (adjacent_ray_gaps j ray).1).trans edge.symm
  · apply span_sides_of_turn_child_with_one_exit_side chain stations checked (Fin.last m) false
      onlyTurns
    intro j p leaving own incident
    have ray := isRay leaving own incident
    rcases (chain.ray_leaves_iff checked ray).mp leaving with ⟨right, edge⟩ | ⟨left, edge⟩
    · rw [samePort leaving own right incident (rightIncident j)]
      exact (congrArg x (adjacent_ray_gaps j ray).2).trans edge.symm
    · exact (spans (exitRight ray left edge)).elim

/-- Turn-only end children with spanning ports supply the two end
parities independently of the interior child orders. -/
theorem Blocks.HasCoveredCeilingWithEndParities.of_turn_only_end_children_with_spanning_ports
    {order : WordDrawingOrder x height} {injective : Function.Injective height}
    {g : Gap word} {m : Nat} (chain : CoveredCeilingChain order injective g m)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true) (covered : GapCovered x height g)
    (columns : blocks.columns i = insert g chain.lowerColumns)
    (turnSpans : ∀ j, IncidentCut chain.lowerColumns g j → ∃ t, chain.Spans t (portColumn g j))
    (exterior : blocks.LowerPortsSpan chain i)
    (endTurns : ∀ t : Fin (m + 1), (t = 0 ∨ t = Fin.last m) →
      ∀ j : Fin word.length, chain.Owns t j.castSucc → chain.Owns t j.succ →
        (word.get j).switchWalls = false) :
    blocks.HasCoveredCeilingWithEndParities i order injective g :=
  ⟨covered,m,chain,columns,fun t atEnd =>
    blocks.end_child_span_sides_of_spanning_ports chain stations checked covered columns
      turnSpans exterior atEnd (endTurns t atEnd)⟩

/-- The same spanning ports determine the span sides of this covered
ceiling, so its order and span parity can be used together in induction. -/
theorem Blocks.covered_span_sides_of_turn_only_children_with_spanning_ports
    {order : WordDrawingOrder x height} {injective : Function.Injective height}
    {g : Gap word} {m : Nat} (chain : CoveredCeilingChain order injective g m)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true) (covered : GapCovered x height g)
    (columns : blocks.columns i = insert g chain.lowerColumns)
    (turnSpans : ∀ j, IncidentCut chain.lowerColumns g j → ∃ t, chain.Spans t (portColumn g j))
    (exterior : blocks.LowerPortsSpan chain i)
    (onlyTurns : ∀ t (j : Fin word.length), chain.Owns t j.castSucc → chain.Owns t j.succ →
      (word.get j).switchWalls = false)
    (opposite : ∀ l r : Fin m, l.val + 1 = r.val →
      (chain.ray l).val.val % 2 ≠ (chain.ray r).val.val % 2) :
    (gapSegment order injective g).SpanSidesOpposite :=
  chain.spanSidesOpposite_of_end_children stations checked covered opposite
    (fun t atEnd => blocks.end_child_span_sides_of_spanning_ports chain stations checked covered columns
      turnSpans exterior atEnd (onlyTurns t))

/-- Given the interior orders and spanning ports, construct the end
orders when every retained cut in an end child is a turn. -/
noncomputable def Blocks.SpanningCoveredCeiling.of_turn_only_end_children
    {order : WordDrawingOrder x height} {injective : Function.Injective height}
    {g : Gap word} {m : Nat} (chain : CoveredCeilingChain order injective g m)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true) (covered : GapCovered x height g)
    (columns : blocks.columns i = insert g chain.lowerColumns)
    (turnSpans : ∀ j, IncidentCut chain.lowerColumns g j → ∃ t, chain.Spans t (portColumn g j))
    (exterior : blocks.LowerPortsSpan chain i)
    (endTurns : ∀ t : Fin (m + 1), (t = 0 ∨ t = Fin.last m) →
      ∀ j : Fin word.length, chain.Owns t j.castSucc → chain.Owns t j.succ →
        (word.get j).switchWalls = false)
    (opposite : ∀ l r : Fin m, l.val + 1 = r.val →
      (chain.ray l).val.val % 2 ≠ (chain.ray r).val.val % 2)
    (interior : ∀ t : Fin (m + 1), ¬ (t = 0 ∨ t = Fin.last m) →
      Nonempty ((chain.partition first stations checked opposite).ChildOrder height t)) :
    blocks.SpanningCoveredCeiling i order injective stations checked := by
  have turns (j) (incident : IncidentCut chain.lowerColumns g j) :
      (x (markerPoint j) = x (gapLeft word g) →
        x (gapRight word (portColumn g j)) = (chain.component 0).val.val.spanRight) ∧
      (x (markerPoint j) = x (gapRight word g) →
        x (gapLeft word (portColumn g j)) = (chain.component (Fin.last m)).val.val.spanLeft) := by
    obtain ⟨t, own, left, right⟩ := turnSpans j incident
    have diff := (order.gaps g).ne
    rcases chain.incident_turn_port_at_end stations checked incident with
      ⟨near, marker, _⟩ | ⟨near, marker, _⟩
    · exact ⟨fun _ => chain.owns_unique checked own near ▸ right,
        fun h => (diff (marker.symm.trans h)).elim⟩
    · exact ⟨fun h => (diff (h.symm.trans marker)).elim,
        fun _ => chain.owns_unique checked own near ▸ left⟩
  refine ⟨g, m, chain, covered, columns, opposite, fun j inc _ => turns j inc, exterior,
    fun t => Classical.choice ?_⟩
  by_cases atEnd : t = 0 ∨ t = Fin.last m
  · refine chain.exists_turn_child_order_of_span_sides stations checked opposite t
      (blocks.end_child_span_sides_of_spanning_ports chain stations checked covered columns
        turnSpans exterior atEnd (endTurns t atEnd))
      (endTurns t atEnd) ?_
    intro j p leaving own incident turn
    obtain ⟨_, left, right⟩ := blocks.ceiling_turn_spans_child chain checked columns turnSpans leaving own incident turn
    exact ⟨fun _ => left, fun _ => right⟩
  · exact interior t atEnd

/-- A covered ceiling can have retained turns in any child when the
ceiling's turn ports and the exterior ports span their children.
Spanning ports or one-sided exits determine the span sides of end children. -/
noncomputable def Blocks.SpanningCoveredCeiling.of_turn_only_children
    {order : WordDrawingOrder x height} {injective : Function.Injective height}
    {g : Gap word} {m : Nat} (chain : CoveredCeilingChain order injective g m)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true) (covered : GapCovered x height g)
    (columns : blocks.columns i = insert g chain.lowerColumns)
    (turnSpans : ∀ j, IncidentCut chain.lowerColumns g j → ∃ t, chain.Spans t (portColumn g j))
    (exterior : blocks.LowerPortsSpan chain i)
    (onlyTurns : ∀ t (j : Fin word.length), chain.Owns t j.castSucc → chain.Owns t j.succ →
      (word.get j).switchWalls = false)
    (opposite : ∀ l r : Fin m, l.val + 1 = r.val →
      (chain.ray l).val.val % 2 ≠ (chain.ray r).val.val % 2) :
    blocks.SpanningCoveredCeiling i order injective stations checked := by
  apply Blocks.SpanningCoveredCeiling.of_turn_only_end_children blocks chain stations checked covered
    columns turnSpans exterior (fun t _ => onlyTurns t) opposite
  intro t atEnd
  push Not at atEnd
  have after : 0 < t.val := Nat.pos_of_ne_zero (fun eq => atEnd.1 (Fin.ext eq))
  have before : t.val < m := lt_of_le_of_ne (Nat.le_of_lt_succ t.isLt) (fun eq => atEnd.2 (Fin.ext eq))
  let l : Fin m := ⟨t.val - 1, by omega⟩
  let r : Fin m := ⟨t.val, before⟩
  have index : l.succ = t := Fin.ext (by change t.val - 1 + 1 = t.val; omega)
  have next : l.val + 1 = r.val := congrArg Fin.val index
  rw [← index]
  exact chain.exists_interior_child_order_of_internal_turns stations checked opposite l r next (onlyTurns l.succ)

/-- A child topped by a covered ceiling whose lower children retain no
cuts. The root identifies the whole child in the parent partition. -/
structure _root_.MapFolding.RayFaceAccounting.CoveredCeilingChain.NestedCoveredCeiling
    {order : WordDrawingOrder x height} {injective : Function.Injective height}
    {g : Gap word} {m : Nat} (parent : CoveredCeilingChain order injective g m) (t : Fin (m + 1)) where
  ceiling : Gap word
  contacts : Nat
  chain : CoveredCeilingChain order injective ceiling contacts
  covered : GapCovered x height ceiling
  nonempty : 0 < contacts
  root : gapSegment order injective ceiling = (parent.component t).val.val.ofBelowHeight
  noCut : ∀ v (j : Fin word.length), ¬ (chain.Owns v j.castSucc ∧ chain.Owns v j.succ)

private theorem Blocks.opposite_contacts_and_interior_orders_of_nested_children
    {order : WordDrawingOrder x height} {injective : Function.Injective height}
    {g : Gap word} {m : Nat} (chain : CoveredCeilingChain order injective g m)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true) (covered : GapCovered x height g)
    (columns : blocks.columns i = insert g chain.lowerColumns)
    (endTurns : ∀ t : Fin (m + 1), (t = 0 ∨ t = Fin.last m) →
      ∀ j : Fin word.length, chain.Owns t j.castSucc → chain.Owns t j.succ →
        (word.get j).switchWalls = false)
    {u : Fin (m + 1)} (start : chain.Owns u 0) (finish : chain.Owns u (Fin.last word.length))
    (interior : ∀ t : Fin (m + 1), 0 < t.val → t.val < m →
      (∀ j : Fin word.length, chain.Owns t j.castSucc → chain.Owns t j.succ →
        (word.get j).switchWalls = false) ∨
      (t ≠ u ∧ Nonempty (chain.NestedCoveredCeiling t))) :
    ∃ opposite : ∀ l r : Fin m, l.val + 1 = r.val →
        (chain.ray l).val.val % 2 ≠ (chain.ray r).val.val % 2,
      ∀ t : Fin (m + 1), ¬ (t = 0 ∨ t = Fin.last m) →
        Nonempty ((chain.partition first stations checked opposite).ChildOrder height t) := by
  have bounds (t : Fin (m + 1)) (inside : ¬ (t = 0 ∨ t = Fin.last m)) : 0 < t.val ∧ t.val < m :=
    ⟨Nat.pos_of_ne_zero (fun eq => inside (Or.inl (Fin.ext eq))),
      lt_of_le_of_ne (Nat.le_of_lt_succ t.isLt) (fun eq => inside (Or.inr (Fin.ext eq)))⟩
  have turnEven (t : Fin (m + 1)) (turns : ∀ j : Fin word.length, chain.Owns t j.castSucc →
      chain.Owns t j.succ → (word.get j).switchWalls = false) : Even (chain.childRays t).card := by
    rw [chain.childRays_eq_empty_of_internal_turns t turns,Finset.card_empty]
    exact Even.zero
  have even (t : Fin (m + 1)) : Even (chain.childRays t).card := by
    by_cases endChild : t = 0 ∨ t = Fin.last m
    · exact turnEven t (endTurns t endChild)
    · obtain ⟨after,before⟩ := bounds t endChild
      rcases interior t after before with turns | ⟨different,⟨nested⟩⟩
      · exact turnEven t turns
      · exact blocks.even_child_rays_of_nested_covered_ceiling chain stations checked columns after before
          different start finish nested.chain nested.root nested.noCut
  have opposite := blocks.opposite_contacts_of_even_child_rays_with_word_ends_in_child
    chain stations checked covered columns even start finish
  refine ⟨opposite,?_⟩
  intro t endChild
  obtain ⟨after,before⟩ := bounds t endChild
  rcases interior t after before with turns | ⟨different,⟨nested⟩⟩
  · let l : Fin m := ⟨t.val - 1, by omega⟩
    let r : Fin m := ⟨t.val, before⟩
    have index : l.succ = t := Fin.ext (by change t.val - 1 + 1 = t.val; omega)
    have next : l.val + 1 = r.val := congrArg Fin.val index
    rw [← index] at turns ⊢
    exact chain.exists_interior_child_order_of_internal_turns stations checked opposite l r next turns
  · exact chain.exists_interior_child_order_of_covered_ceiling stations checked opposite t after before
      nested.chain nested.covered nested.nonempty nested.root
      (fun own => different (chain.owns_unique checked own start))
      (fun own => different (chain.owns_unique checked own finish)) nested.noCut

/-- A covered ceiling can retain turns in both end children and contain
nested covered ceilings in its interior. The turn and exterior ports
of the parent ceiling span their children. -/
noncomputable def Blocks.SpanningCoveredCeiling.of_spanning_ports_and_nested_children
    {order : WordDrawingOrder x height} {injective : Function.Injective height}
    {g : Gap word} {m : Nat} (chain : CoveredCeilingChain order injective g m)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true) (covered : GapCovered x height g)
    (columns : blocks.columns i = insert g chain.lowerColumns)
    (turnSpans : ∀ j, IncidentCut chain.lowerColumns g j → ∃ t, chain.Spans t (portColumn g j))
    (exterior : blocks.LowerPortsSpan chain i)
    (endTurns : ∀ t : Fin (m + 1), (t = 0 ∨ t = Fin.last m) →
      ∀ j : Fin word.length, chain.Owns t j.castSucc → chain.Owns t j.succ →
        (word.get j).switchWalls = false)
    {u : Fin (m + 1)} (start : chain.Owns u 0) (finish : chain.Owns u (Fin.last word.length))
    (interior : ∀ t : Fin (m + 1), 0 < t.val → t.val < m →
      (∀ j : Fin word.length, chain.Owns t j.castSucc → chain.Owns t j.succ →
        (word.get j).switchWalls = false) ∨
      (t ≠ u ∧ Nonempty (chain.NestedCoveredCeiling t))) :
    blocks.SpanningCoveredCeiling i order injective stations checked := by
  have prepared := blocks.opposite_contacts_and_interior_orders_of_nested_children
    chain stations checked covered columns endTurns start finish interior
  exact Blocks.SpanningCoveredCeiling.of_turn_only_end_children blocks chain stations checked covered
    columns turnSpans exterior endTurns (Classical.choose prepared) (Classical.choose_spec prepared)

/-- A covered ceiling may have both turn-only children and children
that are themselves covered ceilings with cut-free lower children.
The two word endpoints lie in one child, and a nested ceiling is in a
different interior child. -/
noncomputable def Blocks.SpanningCoveredCeiling.of_nonterminal_ports_and_nested_children
    {order : WordDrawingOrder x height} {injective : Function.Injective height}
    {g : Gap word} {m : Nat} (chain : CoveredCeilingChain order injective g m)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true) (covered : GapCovered x height g)
    (columns : blocks.columns i = insert g chain.lowerColumns) (nonempty : 0 < m)
    (turnPorts : ∀ j, IncidentCut chain.lowerColumns g j →
      portColumn g j ≠ 0 ∧ portColumn g j ≠ Fin.last word.length)
    (exterior : blocks.LowerPortsNonterminal chain i)
    (noEndCuts : ∀ t : Fin (m + 1), (t = 0 ∨ t = Fin.last m) →
      ∀ j : Fin word.length, ¬ (chain.Owns t j.castSucc ∧ chain.Owns t j.succ))
    {u : Fin (m + 1)} (start : chain.Owns u 0) (finish : chain.Owns u (Fin.last word.length))
    (interior : ∀ t : Fin (m + 1), 0 < t.val → t.val < m →
      (∀ j : Fin word.length, chain.Owns t j.castSucc → chain.Owns t j.succ →
        (word.get j).switchWalls = false) ∨
      (t ≠ u ∧ Nonempty (chain.NestedCoveredCeiling t))) :
    blocks.SpanningCoveredCeiling i order injective stations checked := by
  have prepared := blocks.opposite_contacts_and_interior_orders_of_nested_children
    chain stations checked covered columns
    (fun t endChild j a b => (noEndCuts t endChild j ⟨a,b⟩).elim) start finish interior
  let opposite := Classical.choose prepared
  have childOrders := Classical.choose_spec prepared
  refine ⟨g, m, chain, covered, columns, opposite,
    fun j inc pos => chain.nonterminal_turn_port_reaches_contact_of_no_end_cuts stations checked noEndCuts inc pos
      (turnPorts j inc).1 (turnPorts j inc).2,
    blocks.lowerPortsSpan_of_no_retained_end_cuts chain stations checked columns nonempty noEndCuts exterior,
    fun t => Classical.choice ?_⟩
  by_cases endChild : t = 0 ∨ t = Fin.last m
  · exact chain.child_order_of_no_retained_cuts first stations checked opposite t (noEndCuts t endChild)
  · exact childOrders t endChild

/-- A turn-only overlap component has a local wall order of arbitrary size. -/
theorem Blocks.exists_local_wall_order_of_internal_turns
    (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true) (onlyTurns : blocks.InternalTurns i) :
    Nonempty (blocks.LocalWallOrder height i) :=
  (blocks.exists_local_wall_order_iff_turn_forest onlyTurns).mpr
    (blocks.exists_turn_forest_of_internal_turns order injective stations checked onlyTurns)

/-- A turn-only component can use the terminal-ray-order case of assembly. -/
theorem Blocks.hasLocalOrderWithTerminalRays_of_internal_turns
    (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true) (onlyTurns : blocks.InternalTurns i) :
    blocks.HasLocalOrderWithTerminalRays height i :=
  ⟨blocks.exists_local_wall_order_of_internal_turns order injective stations checked onlyTurns,
    fun c kept ray => Bool.noConfusion ((onlyTurns c kept).symm.trans ray)⟩

/-- Assemble a stack when each component is small, has at most one
nonoverlapping pair, has a local order with terminal internal rays,
or has only turns at its internal junctions. -/
theorem Blocks.exists_layout_of_internal_turn_components
    (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true)
    (top : ∀ a b : Gap word, blocks.index a = blocks.index b ↔
      Segment.topComponent checked (RayFaceAccounting.gapSegment order injective a) =
        Segment.topComponent checked (RayFaceAccounting.gapSegment order injective b))
    (coverage : ∀ i, (blocks.columns i).card ≤ 3 ∨ ¬ blocks.HasTwoDisjointPairs i ∨
      blocks.HasLocalOrderWithTerminalRays height i ∨ blocks.InternalTurns i) :
    ∃ layout : TunnelWallOrder first word.get, RespectsTunnelNesting layout x height := by
  apply blocks.exists_layout_of_small_or_at_most_one_disjoint_pair_or_terminal_ray_order
    order injective stations checked top
  intro i
  rcases coverage i with small | few | givenOrder | turns
  · exact Or.inl small
  · exact Or.inr ((blocks.commonSection_or_oneDisjointPair_of_not_two order.gaps few).imp_right Or.inl)
  · exact Or.inr (Or.inr (Or.inr givenOrder))
  · exact Or.inr (Or.inr (Or.inr
      (blocks.hasLocalOrderWithTerminalRays_of_internal_turns order injective stations checked turns)))

end MapFolding.ComponentAssembly
