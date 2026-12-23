import MapFolding.DiagramStrip
import MapFolding.GluingEncoding
import MapFolding.CoordinateOrder
import MapFolding.SingleRun
import MapFolding.ComponentAssembly
import MapFolding.BoundaryFiniteCaps
import MapFolding.TurnForest
import MapFolding.ValleyObstruction
import Mathlib.Tactic.FinCases

/-! Static layer orders for examples in Morgan's thesis. -/

namespace MapFolding

/-- The assignment labeled ENWS in §2.2.1, with a valley at the left of the seam. -/
def enws : Assignment 5 :=
  Assignment.fromJunctions false fun j => ([.east, .north, .west, .south] : List Junction).get j

/-- Ranks, from zero at the bottom, in original sheet order across each row. -/
def enwsRanking : Ranking 5 := fun (i, j) =>
  if i = 0 then ([4, 3, 5, 0, 9] : List (Fin 10)).get j
  else ([1, 2, 6, 7, 8] : List (Fin 10)).get j

theorem enws_word : enws.junctions = some [.east, .north, .west, .south] := by decide

theorem enws_validStack : ValidStack enws enwsRanking :=
  (checkStack_iff enws enwsRanking).mp (by decide)

/-- §2.2.1 calls ENWS nonfoldable, but this assignment passes the static
foldability conditions of §1.1.3. -/
theorem enws_flatFoldable : FlatFoldable enws :=
  ⟨enwsRanking, enws_validStack⟩


/-- In this drawing the last run extends past the east turn before the S ray.
Its leading segment is therefore unconstrained. The N ray has no run below it. -/
def enwsRayDiagram : List RayDiagram.Run :=
  [⟨2, 3, 1, []⟩, ⟨3, 0, 0, [(1, .north)]⟩, ⟨0, 5, 2, [(4, .south)]⟩]

theorem enws_ray_word : RayDiagram.word enwsRayDiagram = [.east, .north, .west, .south] := by
  decide

theorem enws_validRayDiagram : RayDiagram.check enwsRayDiagram = true := by
  decide

theorem enws_accepted : GluingCandidate.solveWordCached [.east, .north, .west, .south] = true :=
  (GluingCandidate.AcceptedGap.solveWordCached_iff_diagram _).mpr
    ⟨enwsRayDiagram, enws_ray_word, enws_validRayDiagram⟩

/-- Inserting WE between the N and W of ENWS produces a nonfoldable word.
The same-side turn constraints force a ray tunnel between the inner and
outer tunnels of another turn on its folded side. -/
theorem enwews_not_flatFoldable :
    ¬ FlatFoldable (Assignment.fromJunctions false
      ([.east, .north, .west, .east, .west, .south] : List Junction).get) := by
  rw [flatFoldable_iff_tunnelWallOrder]
  rintro ⟨layout⟩
  let t := wallInterval layout.wallRank
  have outer : InsideTunnel (t 3) (t 5) :=
    layout.same_side_ray_turn_force_inside (j := 5) (k := 3) (by decide) (by decide)
      (by decide) (by decide) (Or.inl rfl) (layout.turn_inner_inside 4 (by decide))
  have inner : InsideTunnel (t 4) (t 2) :=
    layout.same_side_turns_force_inside (j := 4) (k := 2) (by decide) (by decide)
      (by decide) (by decide) outer (layout.turn_inner_inside 3 (by decide))
  exact TunnelForest.turn_ray_forbids_intermediate layout (j := 3) (k := 1)
    (by decide) (by decide) (by decide) (by decide) (Or.inr rfl)
    (layout.turn_inner_inside 2 (by decide)) inner

private abbrev newsWord : List Junction := [.north, .east, .west, .south]

private theorem news_has_ray_bounds : EastWestBetweenRays newsWord :=
  ⟨0, by decide, by decide, by decide, by decide, by decide⟩

theorem news_not_flatFoldable : ¬ FlatFoldable (Assignment.fromJunctions false newsWord.get) :=
  news_has_ray_bounds.not_flatFoldable false

theorem news_rejected : GluingCandidate.solveWordCached newsWord = false :=
  GluingCandidate.solveWordCached_reject_eastWestBetweenRays news_has_ray_bounds

private abbrev nenwsWord : List Junction := [.north, .east, .north, .west, .south]

private def nenwsMiddle : RayDiagram.Run := ⟨3, 0, 0, [(2, .north)]⟩

private def nenwsDiagram : List RayDiagram.Run :=
  [⟨1, 3, 1, [(2, .north)]⟩, nenwsMiddle, ⟨0, 5, 2, [(4, .south)]⟩]

/-- The middle north marker of NENWS bounds two unconstrained segments
in a checked ray diagram. Deleting it gives NEWS, which does not fold. -/
theorem nenws_unconstrained_ray_deletion :
    RayDiagram.word nenwsDiagram = nenwsWord ∧ RayDiagram.check nenwsDiagram = true ∧
    RayDiagram.constrained nenwsDiagram nenwsMiddle 0 2 = false ∧
    RayDiagram.constrained nenwsDiagram nenwsMiddle 2 3 = false ∧
    FlatFoldable (Assignment.fromJunctions false nenwsWord.get) ∧
    ¬ FlatFoldable (Assignment.fromJunctions false (nenwsWord.eraseIdx 2).get) := by
  let rank : Ranking 6 := fun (row, col) =>
    if row = 0 then ([6, 7, 8, 5, 11, 0] : List (Fin 12)).get col
    else ([3, 10, 9, 4, 2, 1] : List (Fin 12)).get col
  exact ⟨by decide, by decide, by decide, by decide,
    ⟨rank, (checkStack_iff (Assignment.fromJunctions false nenwsWord.get) rank).mp (by decide)⟩,
    news_not_flatFoldable⟩

/-- The other north marker reaches the deleted marker's run. -/
theorem nenws_deletion_loses_ray_matching :
    RayDiagram.matchingRays
      [⟨1, 3, 1, [(2, .north)]⟩, ⟨3, 0, 0, []⟩, ⟨0, 5, 2, [(4, .south)]⟩] = false := by
  decide

/-- Deleting the first WE pair of NWEEWS leaves NEWS. The longer word
has a valid stack even though the shortened word does not. -/
theorem nweews_flatFoldable :
    FlatFoldable (Assignment.fromJunctions false
      ([.north, .west, .east, .east, .west, .south] : List Junction).get) := by
  let word := ([.north, .west, .east, .east, .west, .south] : List Junction)
  let rank : Ranking 7 := fun (row, col) =>
    if row = 0 then ([1, 6, 3, 4, 5, 2, 13] : List (Fin 14)).get col
    else ([0, 7, 10, 9, 8, 11, 12] : List (Fin 14)).get col
  exact ⟨rank, (checkStack_iff (Assignment.fromJunctions false word.get) rank).mp (by decide)⟩

private def nweewsUnconstrainedRun : RayDiagram.Run := ⟨5, 1, 3, []⟩

private def nweewsDiagram : List RayDiagram.Run :=
  [⟨3, 5, 0, [(4, .north)]⟩, nweewsUnconstrainedRun, ⟨1, 2, 2, []⟩, ⟨2, 0, 1, []⟩,
    ⟨0, 7, 4, [(6, .south)]⟩]

/-- In this checked drawing of NWEEWS, the first W and E bound an
unconstrained segment. Deleting both markers gives nonfoldable NEWS. -/
theorem nweews_unconstrained_turn_pair_deletion :
    RayDiagram.word nweewsDiagram = [.north, .west, .east, .east, .west, .south] ∧
    RayDiagram.check nweewsDiagram = true ∧
    RayDiagram.constrained nweewsDiagram nweewsUnconstrainedRun 1 5 = false ∧
    ¬ FlatFoldable (Assignment.fromJunctions false
      (((RayDiagram.word nweewsDiagram).eraseIdx 1).eraseIdx 1).get) :=
  ⟨by decide, by decide, by decide, news_not_flatFoldable⟩

open GluingCandidate in
/-- The same deletion can change the cached solver's answer. -/
theorem nweews_accepted : solveWordCached [.north, .west, .east, .east, .west, .south] = true :=
  (AcceptedGap.solveWordCached_iff_diagram _).mpr
    ⟨nweewsDiagram, nweews_unconstrained_turn_pair_deletion.1, nweews_unconstrained_turn_pair_deletion.2.1⟩


/-- A nearby obstruction. Changing the word to NEWN forces crossing creases. -/
def newn : Assignment 5 :=
  Assignment.fromJunctions false fun j => ([.north, .east, .west, .north] : List Junction).get j

theorem newn_word : newn.junctions = some [.north, .east, .west, .north] := by decide

theorem newn_not_flatFoldable : ¬ FlatFoldable newn :=
  (show EastWestBetweenRays [.north, .east, .west, .north] from
    ⟨0, by decide, by decide, by decide, by decide, by decide⟩).not_flatFoldable false

private def exposedTop : RayDiagram.Run := ⟨0, 6, 2, [(5, .south)]⟩
private def exposedBottom : RayDiagram.Run := ⟨6, 2, 1, [(5, .south), (4, .north)]⟩

/-- A valid ray diagram whose first upper gap is only partially covered. -/
def exposedGapDiagram : List RayDiagram.Run := [exposedTop, exposedBottom]

theorem exposedGap_valid : RayDiagram.check exposedGapDiagram = true := by decide

/-- The covered part begins at the lower endpoint, with no visible turn to
the left of the cut. The north ray still contributes one turn before the first
matched south ray. It is permitted because the gap started in exposed space. -/
theorem exposedGap_boundary_check :
    let s := RayDiagram.Facing.extract exposedTop exposedBottom 2 6
    s.leftDifference = -1 ∧
    RayMatching.check 0 0 s.top s.bottom = false ∧
    RayMatching.checkFiniteTransition ⟨false, 0⟩ ⟨true, 0⟩ s.top s.bottom = true := by
  decide

private theorem mem_activePorts {n : Nat} (o : HiddenTree.Oracles n 3) (v : Fin n)
    (p : Fin 3) : p ∈ (List.finRange 3).filter (o.active v) ↔ o.active v p = true := by
  simp

private theorem remainingPort {n : Nat} {o : HiddenTree.Oracles n 3} {v : Fin n}
    {p q r : Fin 3} (ports : (List.finRange 3).filter (o.active v) = [p, q])
    (except : r ≠ q) (active : o.active v r = true) : r = p := by
  have mem := (mem_activePorts o v r).mpr active
  rw [ports] at mem
  exact (List.mem_cons.mp mem).resolve_right (fun h => except (List.mem_singleton.mp h))

private theorem solePort {n : Nat} {o : HiddenTree.Oracles n 3} {v : Fin n}
    {p r : Fin 3} (ports : (List.finRange 3).filter (o.active v) = [p])
    (active : o.active v r = true) : r = p := by
  have mem := (mem_activePorts o v r).mpr active
  rwa [ports, List.mem_singleton] at mem

private theorem closedPorts {n : Nat} {o : HiddenTree.Oracles n 3} {v : Fin n}
    {p : Fin 3} (ports : (List.finRange 3).filter (o.active v) = [p]) :
    ∀ r, r ≠ p → o.active v r = false := by
  intro r different
  cases h : o.active v r
  · rfl
  · exact (different (solePort ports h)).elim

/-- The opening assigns the two ends of a straight run to an upper strip,
even though both contacts at both ends are unbounded. -/
theorem singleRun_gluing :
    GluingCandidate.solveAt (RayDiagram.word [RayDiagram.singleRun [.north, .south]]) 0 = true := by
  let table := RayDiagram.diagramCandidates [RayDiagram.singleRun [.north, .south]] 0
  let o := GluingCandidate.selectedOracles table
  apply GluingCandidate.solveAt_of_selected_solution table
  let v : Fin table.size := ⟨2, by decide⟩
  let u : Fin table.size := ⟨12, by decide⟩
  refine ⟨v, by decide, fun p active => ?_⟩
  have eq : p = 1 := solePort (o := o) (v := v) (by decide) active
  subst p
  exact .leaf (u := u) (q := 2) (by decide) (by decide) (by decide)
    (closedPorts (o := o) (v := u) (p := 2) (by decide)) (by decide)

private def wnww : List Junction := [.west, .north, .west, .west]

private def wnwwStart : GluingCandidate.ExteriorCandidate 4 := ⟨0, 1, 6, 4⟩
private def wnwwLastTurn : GluingCandidate.ExteriorCandidate 4 := ⟨4, 7, 2, 0⟩

private def wnwwCandidates : Array (GluingCandidate.Prepared wnww 3) :=
  ([GluingCandidate.Prepared.withMask wnww 3 ⟨3, 5, 5, 0⟩ true 2,
    GluingCandidate.Prepared.withMask wnww 3 ⟨5, 6, 3, 0⟩ true 6,
    GluingCandidate.Prepared.withMask wnww 3 wnwwLastTurn true 6,
    GluingCandidate.Prepared.withMask wnww 3 ⟨1, 8, 8, 0⟩ true 5,
    GluingCandidate.Prepared.withMask wnww 3 wnwwStart false 4].filterMap id).toArray

/-- The local checks accept these contacts and exterior labels for WNWW. -/
private theorem wnwwCandidates_checked :
    HiddenTree.HasSolution (GluingCandidate.selectedOracles wnwwCandidates) := by
  let o := GluingCandidate.selectedOracles wnwwCandidates
  let root : Fin wnwwCandidates.size := ⟨0, by decide⟩
  let finish : Fin wnwwCandidates.size := ⟨1, by decide⟩
  let lastTurn : Fin wnwwCandidates.size := ⟨2, by decide⟩
  let firstTurn : Fin wnwwCandidates.size := ⟨3, by decide⟩
  let start : Fin wnwwCandidates.size := ⟨4, by decide⟩
  refine ⟨root, by decide, fun p active => ?_⟩
  have eq : p = 1 := solePort (o := o) (v := root) (by decide) active
  subst p
  refine .join (u := finish) (q := 2) (by decide) (by decide) (by decide) (by decide)
    ⟨1, by decide, by decide⟩ (fun p other active => ?_)
  have eq : p = 1 := remainingPort (o := o) (v := finish) (by decide) other active
  subst p
  refine .join (u := lastTurn) (q := 2) (by decide) (by decide) (by decide) (by decide)
    ⟨1, by decide, by decide⟩ (fun p other active => ?_)
  have eq : p = 1 := remainingPort (o := o) (v := lastTurn) (by decide) other active
  subst p
  refine .join (u := firstTurn) (q := 2) (by decide) (by decide) (by decide) (by decide)
    ⟨0, by decide, by decide⟩ (fun p other active => ?_)
  have eq : p = 0 := remainingPort (o := o) (v := firstTurn) (by decide) other active
  subst p
  exact .leaf (u := start) (q := 2) (by decide) (by decide) (by decide)
    (closedPorts (o := o) (v := start) (p := 2) (by decide)) (by decide)

/-- The two finite contacts force the start to the right of the last turn.
The exterior rank labels of these stations order them the other way. -/
theorem wnww_exterior_ranks_inconsistent :
    GluingCandidate.solveSelected wnwwCandidates = true ∧
      ¬ ∃ x : GluingCandidate.WordPoint wnww → Nat,
        (∀ g, wnwwStart.gluing.topGap = some g → GluingCandidate.InGap x wnwwStart.station g) ∧
        (∀ g, wnwwLastTurn.gluing.bottomGap = some g → GluingCandidate.InGap x wnwwLastTurn.station g) ∧
        ∀ i j, wnwwStart.rank? = some i → wnwwLastTurn.rank? = some j → i < j →
          x wnwwStart.station < x wnwwLastTurn.station := by
  refine ⟨(HiddenTree.solve_iff _).mpr wnwwCandidates_checked, ?_⟩
  rintro ⟨x, start, lastTurn, respects⟩
  have earlier : x wnwwStart.station < x wnwwLastTurn.station :=
    respects 1 2 (by decide) (by decide) (by decide)
  have fromMarker : x 2 < x wnwwStart.station := (start 1 (by decide)).1
  have toMarker : x wnwwLastTurn.station < x 2 := (lastTurn 2 (by decide)).2
  omega

/-- The word with the inconsistent exterior labels still has a valid diagram. -/
theorem wnww_hasRayDiagram : ∃ runs, RayDiagram.word runs = wnww ∧ RayDiagram.check runs = true := by
  exact ⟨[⟨4, 5, 0, []⟩, ⟨5, 0, 1, [(3, .north)]⟩, ⟨0, 2, 2, []⟩, ⟨2, 1, 3, []⟩],
    by decide, by decide⟩

/-- The full recurrence accepts the contacts of the ENWS diagram. Its
leftmost station is the interior west turn. -/
theorem enws_gluing : GluingCandidate.solveAt (RayDiagram.word enwsRayDiagram) 3 = true := by
  let table := RayDiagram.diagramCandidates enwsRayDiagram 3
  let o := GluingCandidate.selectedOracles table
  apply GluingCandidate.solveAt_of_selected_solution table
  let v : Fin table.size := ⟨18, by decide⟩
  let a : Fin table.size := ⟨29, by decide⟩
  let b : Fin table.size := ⟨13, by decide⟩
  let c : Fin table.size := ⟨4, by decide⟩
  refine ⟨v, by decide, fun p active => ?_⟩
  have eq : p = 1 := solePort (o := o) (v := v) (by decide) active
  subst p
  refine .join (u := a) (q := 2) (by decide) (by decide) (by decide) (by decide)
    ⟨0, by decide, by decide⟩ (fun r other active => ?_)
  have eq : r = 0 := remainingPort (o := o) (v := a) (by decide) other active
  subst r
  refine .join (u := b) (q := 2) (by decide) (by decide) (by decide) (by decide)
    ⟨0, by decide, by decide⟩ (fun r other active => ?_)
  have eq : r = 0 := remainingPort (o := o) (v := b) (by decide) other active
  subst r
  exact .leaf (u := c) (q := 2) (by decide) (by decide) (by decide)
    (closedPorts (o := o) (v := c) (p := 2) (by decide)) (by decide)

/-- The partially exposed gap is compatible with the exterior and strip
checks of the recurrence. -/
theorem exposedGap_gluing : GluingCandidate.solveAt (RayDiagram.word exposedGapDiagram) 0 = true := by
  let table := RayDiagram.diagramCandidates exposedGapDiagram 0
  let o := GluingCandidate.selectedOracles table
  apply GluingCandidate.solveAt_of_selected_solution table
  let v : Fin table.size := ⟨2, by decide⟩
  let a : Fin table.size := ⟨13, by decide⟩
  let b : Fin table.size := ⟨20, by decide⟩
  refine ⟨v, by decide, fun p active => ?_⟩
  have eq : p = 1 := solePort (o := o) (v := v) (by decide) active
  subst p
  refine .join (u := a) (q := 2) (by decide) (by decide) (by decide) (by decide)
    ⟨0, by decide, by decide⟩ (fun r other active => ?_)
  have eq : r = 0 := remainingPort (o := o) (v := a) (by decide) other active
  subst r
  exact .leaf (u := b) (q := 2) (by decide) (by decide) (by decide)
    (closedPorts (o := o) (v := b) (p := 2) (by decide)) (by decide)

end MapFolding

namespace MapFolding.ComponentAssembly

open GluingCandidate StackAssembly TunnelInsertion TunnelWallOrder

private def weeWord : List Junction := [.west, .east, .east]

private def weeX : WordPoint weeWord → Nat := ([5, 6, 0, 4, 2] : List Nat).get

private def weeHeight : RunIndex weeWord → Nat := ([1, 3, 2, 0] : List Nat).get

private def weeRetained : Finset (Gap weeWord) := Finset.univ.erase 1

private def weeOld : PartialWallOrder false weeWord.get weeRetained where
  coord p := if p.1 then ([4, 0, 5, 3] : List Nat).get p.2 else ([1, 0, 0, 2] : List Nat).get p.2
  distinct := by unfold Set.InjOn; decide
  ordered := by decide
  laminar := by unfold LaminarTunnels coordinateInterval BelowTunnel InsideTunnel; decide
  step := by
    intro j
    have bound : j.val < 3 := j.isLt
    have casesJ : j = ⟨0, by decide⟩ ∨ j = ⟨1, by decide⟩ ∨ j = ⟨2, by decide⟩ := by
      simp only [Fin.ext_iff]
      omega
    rcases casesJ with rfl | rfl | rfl
    · intro retained
      exact ((by decide : (1 : Gap weeWord) ∉ weeRetained) retained.2).elim
    · intro retained
      exact ((by decide : (1 : Gap weeWord) ∉ weeRetained) retained.1).elim
    · intro _
      change 0 < 2 ∧ 3 < 5
      decide
  links := by unfold RetainedCut linkCrosses Alternates; decide

/-- In this checked WEE diagram the indicated partial wall order respects
all overlaps below the highest gap. It has no extension that preserves
its comparisons and the overlaps of the whole diagram. -/
theorem wee_partial_order_does_not_extend :
    RayDiagram.check (RayDiagram.drawWord weeX weeHeight) = true ∧
      (∀ {i k : Gap weeWord}, i ≠ 1 → k ≠ 1 →
        weeHeight (gapRun weeWord i) < weeHeight (gapRun weeWord k) → GapOverlap weeX i k →
          InsideTunnel (coordinateInterval weeOld.coord i) (coordinateInterval weeOld.coord k)) ∧
      ¬ (∃ layout : TunnelWallOrder false weeWord.get,
        RespectsTunnelNesting layout weeX weeHeight ∧
        SameComparisons weeRetained (fun p => (layout.wallRank p).val) weeOld.coord) := by
  have order : RayDiagram.WordDrawingOrder weeX weeHeight := by
    constructor
    · decide
    · decide
    · decide
  have highest : ∀ k : Gap weeWord, k ≠ 1 →
      weeHeight (gapRun weeWord k) < weeHeight (gapRun weeWord 1) := by decide
  have contains : ∀ {i k : Gap weeWord}, i ≠ 1 → k ≠ 1 →
      weeHeight (gapRun weeWord i) < weeHeight (gapRun weeWord k) → GapOverlap weeX i k →
        InsideTunnel (coordinateInterval weeOld.coord i) (coordinateInterval weeOld.coord k) := by
    unfold GapOverlap InsideTunnel coordinateInterval
    decide
  refine ⟨by decide, contains, ?_⟩
  intro extended
  obtain ⟨lo, hi, slots⟩ := (highest_gap_extension_iff_slots false order highest weeOld contains).mp extended
  have fit := slots.turns ⟨1, by decide⟩ (by unfold IncidentCut; decide)
  have limit : lo ≤ 0 := fit.1
  have link := slots.links ⟨0, by decide⟩ ⟨2, by decide⟩ (by unfold IncidentCut; decide)
    (by unfold RetainedCut; decide) (by decide) false false
  have inside : BetweenWalls 0 2 1 := Or.inl ⟨by decide, by decide⟩
  have bad := link.mpr inside
  change BetweenSlot 0 2 lo at bad
  unfold BetweenSlot at bad
  omega

private def weewWord : List Junction := [.west, .east, .east, .west]
private def weewX : WordPoint weewWord → Nat := ([7, 8, 4, 6, 0, 2] : List Nat).get
private def weewHeight : RunIndex weewWord → Nat := ([0, 4, 2, 1, 3] : List Nat).get
private def weewRetained : Finset (Gap weewWord) := Finset.univ.erase 1

private def weewOld : PartialWallOrder false weewWord.get weewRetained where
  coord p := if p.1 then ([1, 0, 6, 5, 7] : List Nat).get p.2 else ([0, 0, 3, 4, 2] : List Nat).get p.2
  distinct := by unfold Set.InjOn; decide
  ordered := by decide
  laminar := by unfold LaminarTunnels coordinateInterval BelowTunnel InsideTunnel; decide
  step := by
    intro j
    change Fin 4 at j
    fin_cases j
    · intro kept
      exact ((by decide : (1 : Gap weewWord) ∉ weewRetained) kept.2).elim
    · intro kept
      exact ((by decide : (1 : Gap weewWord) ∉ weewRetained) kept.1).elim
    · intro _
      change 3 < 4 ∧ 5 < 6
      decide
    · intro _
      change 2 < 4 ∧ 5 < 7
      decide
  links := by unfold RetainedCut linkCrosses Alternates; decide

private theorem weewOrder : RayDiagram.WordDrawingOrder weewX weewHeight := by
  constructor <;> decide

private theorem weewInjective : Function.Injective weewHeight := by
  unfold Function.Injective
  decide

private theorem weewHighest : ∀ i : Gap weewWord, i ≠ 1 →
    weewHeight (gapRun weewWord i) < weewHeight (gapRun weewWord 1) := by decide

private theorem weewOldContains : ∀ {i k : Gap weewWord}, i ≠ 1 → k ≠ 1 →
    weewHeight (gapRun weewWord i) < weewHeight (gapRun weewWord k) → GapOverlap weewX i k →
    InsideTunnel (coordinateInterval weewOld.coord i) (coordinateInterval weewOld.coord k) := by
  unfold GapOverlap InsideTunnel coordinateInterval
  decide

private theorem weewMultiple :
    ¬ SameLowerComponent weewOrder weewInjective 1 2 0 := by
  let seg := RayFaceAccounting.gapSegment weewOrder weewInjective
  have bij := RayFaceAccounting.gapSegment_bijective weewOrder weewInjective
  intro path
  change RayDiagram.Segment.ConnectedBelow ((seg 1).height - 1) (seg 2) (seg 0) at path
  have left : (seg 2).right ≤ 7 := by decide
  have result := path.stays_left_of left (fun s low => by
    obtain ⟨k, hk⟩ := bij.2 s
    change seg k = s at hk
    subst s
    change (seg k).run.height ≤ (seg 1).run.height - 1 at low
    rw [RayFaceAccounting.gapSegment_height, RayFaceAccounting.gapSegment_height] at low
    change ¬ (weewX (gapLeft weewWord k) < 7 ∧ 7 < weewX (gapRight weewWord k))
    revert k
    decide)
  change 8 ≤ 7 at result
  omega

private theorem weewConnected (i : Gap weewWord) (ne0 : i ≠ 0) (ne1 : i ≠ 1) :
    SameLowerComponent weewOrder weewInjective 1 i 3 := by
  let seg := RayFaceAccounting.gapSegment weewOrder weewInjective
  have low (k : Gap weewWord) (ne : k ≠ 1) : (seg k).height ≤ (seg 1).height - 1 := by
    change (seg k).run.height ≤ (seg 1).run.height - 1
    rw [RayFaceAccounting.gapSegment_height, RayFaceAccounting.gapSegment_height]
    have := weewHighest k ne
    omega
  have overlaps (k : Gap weewWord) (a : k ≠ 0) (b : k ≠ 1) :
      (seg k).Overlaps (seg 3) := by
    change GapOverlap weewX k 3
    revert k
    unfold GapOverlap
    decide
  exact .of_overlap (low i ne1) (low 3 (by decide)) (overlaps i ne0 ne1)

private theorem weewSeparate {i j : Gap weewWord} (iNe : i ≠ 1) (jNe : j ≠ 1)
    (apart : ¬ SameLowerComponent weewOrder weewInjective 1 i j) :
    BelowTunnel (coordinateInterval weewOld.coord i) (coordinateInterval weewOld.coord j) ∨
      BelowTunnel (coordinateInterval weewOld.coord j) (coordinateInterval weewOld.coord i) := by
  by_cases left : i = 0
  · subst i
    by_cases same : j = 0
    · subst j
      have h : (RayFaceAccounting.gapSegment weewOrder weewInjective 0).height ≤
          (RayFaceAccounting.gapSegment weewOrder weewInjective 1).height - 1 := by
        change (RayFaceAccounting.gapSegment weewOrder weewInjective 0).run.height ≤
          (RayFaceAccounting.gapSegment weewOrder weewInjective 1).run.height - 1
        rw [RayFaceAccounting.gapSegment_height, RayFaceAccounting.gapSegment_height]
        decide
      exact (apart (.refl h)).elim
    · clear apart
      revert j
      unfold BelowTunnel coordinateInterval
      decide
  by_cases right : j = 0
  · subst j
    clear apart
    revert i
    unfold BelowTunnel coordinateInterval
    decide
  exact (apart ((weewConnected i left iNe).trans (weewConnected j right jNe).symm)).elim

/-- Even separate lower components can have a fixed order with a covered
port. The retained order in this WEEW drawing is one such order. -/
theorem weew_separated_order_does_not_extend :
    ¬ (∃ layout : TunnelWallOrder false weewWord.get,
      RespectsTunnelNesting layout weewX weewHeight ∧
      SameComparisons weewRetained (fun p => (layout.wallRank p).val) weewOld.coord) := by
  intro extension
  have xInjective : Function.Injective weewX := by unfold Function.Injective; decide
  have stations : ∀ {s t}, IsStation weewWord s → weewX s = weewX t → s = t :=
    fun _ same => xInjective same
  have checked : RayDiagram.check (RayDiagram.drawWord weewX weewHeight) = true := by decide
  have noSeparator : ∀ j : Fin weewWord.length, (weewWord.get j).switchWalls = true →
      ¬ DiagramSeparator weewX (weewX (markerPoint j)) := by
    have noRay : ∀ j : Fin weewWord.length, (weewWord.get j).switchWalls = false := by decide
    intro j isRay
    rw [noRay j] at isRay
    cases isRay
  have exposed := (highest_gap_extension_iff_exposed_of_separated_components false
    weewOrder weewInjective stations checked noSeparator weewHighest
    ⟨2, 0, by decide, by decide, weewMultiple⟩ weewOld weewOldContains weewSeparate).mp extension
  apply exposed ⟨1, by decide⟩ ⟨3, by decide⟩ (by unfold IncidentCut; decide) (by unfold RetainedCut; decide) (by decide) false false
  unfold BetweenWalls
  decide

end MapFolding.ComponentAssembly
