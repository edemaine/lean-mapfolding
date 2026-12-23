import MapFolding.ExteriorCapOrders

/-! The size induction handles single-gap cuts and two-ray separators. -/

namespace MapFolding.ComponentAssembly

open GluingCandidate RayDiagram RayDiagram.Segment RayFaceAccounting TunnelInsertion DiagramSeparator

/-- A two-ray separator whose first crossing goes right and lies below the return run. -/
def HasRisingRightExcursion {w : List Junction} (x : WordPoint w → Nat) (h : RunIndex w → Nat) : Prop :=
  ∃ line, DiagramSeparator x line ∧ (raysAt x line).card = 2 ∧
    ∃ excursion : TwoRayExcursion (drawWord x h) line,
      excursion.entering.forward = true ∧ excursion.entering.height < excursion.leaving.height

theorem HasRisingRightExcursion.exists_layout {w : List Junction}
    {x : WordPoint w → Nat} {h : RunIndex w → Nat}
    (hasExcursion : HasRisingRightExcursion x h)
    (order : WordDrawingOrder x h) (injective : Function.Injective h)
    (checked : check (drawWord x h) = true)
    (smaller : ∀ u : List Junction, drawingSize u + 2 ≤ drawingSize w → CompatibleDrawingOrders u)
    (first : Bool) :
    ∃ layout : TunnelWallOrder first w.get, RespectsTunnelNesting layout x h := by
  classical
  obtain ⟨line, separator, two, ⟨pre, middle, post, a, b, drawn, enter, leave, apart, fresh⟩, forward, rise⟩ :=
    hasExcursion
  let runs := pre ++ a :: (middle ++ b :: post)
  have drawn : drawWord x h = runs := drawn
  have valid : check runs = true := drawn ▸ checked
  have freshRuns : line ∉ stationAbscissas runs := drawn ▸ fresh
  have bounded (r : Run) (mem : r ∈ runs) : r.right ≤ Finset.univ.sup x := by
    obtain ⟨g, _, _, right⟩ := drawWord_run_span_of_gaps order.gaps (drawn.symm ▸ mem)
    exact right.trans_le (Finset.le_sup (Finset.mem_univ (runRightPoint g).val))
  have read : w = word runs := (word_drawWord_of_order order).symm.trans (congrArg word drawn)
  have assemble {v : List Junction} (read : v = word runs)
      (xs : WordPoint v → Nat) (hs : RunIndex v → Nat)
      (ord : WordDrawingOrder xs hs) (inj : Function.Injective hs) (draw : drawWord xs hs = runs)
      (sep : DiagramSeparator xs line) (rays : (raysAt xs line).card = 2)
      (ih : ∀ u : List Junction, drawingSize u + 2 ≤ drawingSize v → CompatibleDrawingOrders u) :
      ∃ layout : TunnelWallOrder first v.get, RespectsTunnelNesting layout xs hs := by
    subst v
    apply exists_layout_of_right_excursion_of_fewer_rays ord inj draw valid sep rays bounded
      enter leave apart freshRuns forward rise _ first
    intro u len fewer
    exact ih u (by dsimp only [drawingSize, runs]; omega)
  exact assemble read x h order injective drawn separator two smaller

private theorem gap_endpoints_min_max {w : List Junction} {x : WordPoint w → Nat}
    {h : RunIndex w → Nat} (order : WordDrawingOrder x h) (g : Gap w) :
    min (x g.castSucc) (x g.succ) = x (gapLeft w g) ∧
      max (x g.castSucc) (x g.succ) = x (gapRight w g) := by
  have width := order.gaps g
  cases direction : goingRight w g.val <;>
    simp only [gapLeft, gapRight, direction, Bool.false_eq_true, ite_false, ite_true] at width ⊢
  · exact ⟨min_eq_right width.le, max_eq_left width.le⟩
  · exact ⟨min_eq_left width.le, max_eq_right width.le⟩

/-- Coordinates and ray counts at the reflected word indices of a reversed traversal. -/
theorem indexed_reverseRuns_geometry {w v : List Junction} {bound : Nat} {mirror : Bool}
    {x : WordPoint w → Nat} {h : RunIndex w → Nat}
    {xs : WordPoint v → Nat} {hs : RunIndex v → Nat}
    (order : WordDrawingOrder x h) (ord : WordDrawingOrder xs hs)
    (draw : drawWord xs hs = reverseRuns (drawWord x h) bound mirror) (read : v = reverseWord w)
    (within : ∀ p : WordPoint w, x p ≤ bound) :
    let f := reverseX bound mirror
    ∃ e : Gap w ≃ Gap v,
      (∀ g, (e g).val = w.length - g.val) ∧
      (∀ g, hs (gapRun v (e g)) = h (gapRun w g)) ∧
      (∀ g, if mirror then
        xs (gapLeft v (e g)) = f (x (gapRight w g)) ∧ xs (gapRight v (e g)) = f (x (gapLeft w g))
        else xs (gapLeft v (e g)) = x (gapLeft w g) ∧ xs (gapRight v (e g)) = x (gapRight w g)) ∧
      (∀ line, line ≤ bound → (raysAt xs (f line)).card = (raysAt x line).card) := by
  classical
  let f := reverseX bound mirror
  have length : v.length = w.length := (congrArg List.length read).trans (reverseWord_length w)
  let e : Gap w ≃ Gap v := reverseIndex (congrArg (· + 1) length)
  have index (g : Gap w) : (e g).val = w.length - g.val := by
    change g.rev.val = w.length - g.val
    rw [Fin.val_rev]
    omega
  have data : columnData (drawWord xs hs) =
      ((columnData (drawWord x h)).map (fun (h,p,q) => (h, f q, f p))).reverse := by
    rw [draw]
    exact reverseRuns_traversalData _ _ _
  have dataLen : (columnData (drawWord x h)).length = w.length + 1 := by
    have lengths := congrArg List.length ((Segment.all_traversalData (drawWord x h)).trans
      (drawWord_traversalData order))
    simpa [columnData] using lengths
  have same (g : Gap w) :
      (hs (gapRun v (e g)), xs (e g).castSucc, xs (e g).succ) =
        (h (gapRun w g), f (x g.succ), f (x g.castSucc)) := by
    have eq := congrArg (fun data : List (Nat × Nat × Nat) => data[(e g).val]?) data
    have bound : (e g).val < (columnData (drawWord x h)).length := by
      rw [dataLen, ← length]
      exact (e g).isLt
    have atBack : w.length - (e g).val = g.val := by rw [index]; have := g.isLt; omega
    rw [columnDataAtGap ord, List.getElem?_reverse (by simpa only [List.length_map] using bound),
      List.length_map, dataLen, Nat.add_sub_cancel, atBack, List.getElem?_map, columnDataAtGap order] at eq
    exact Option.some.inj eq
  refine ⟨e, index, fun g => congrArg Prod.fst (same g), ?_, ?_⟩
  · intro g
    obtain ⟨left, right⟩ := gap_endpoints_min_max order g
    obtain ⟨leftRev, rightRev⟩ := gap_endpoints_min_max ord (e g)
    obtain ⟨start, finish⟩ := Prod.mk.inj (congrArg Prod.snd (same g))
    change xs (e g).castSucc = f (x g.succ) at start
    change xs (e g).succ = f (x g.castSucc) at finish
    rw [← leftRev, ← rightRev, start, finish, ← left, ← right]
    cases mirror
    · simp [f, reverseX, min_comm, max_comm]
    · have lo := within g.castSucc
      have hi := within g.succ
      simp only [f, reverseX, ite_true]
      omega
  · intro line lineBound
    let r : Fin w.length ≃ Fin v.length := reverseIndex length
    have label (j : Fin w.length) : (v.get (r j)).switchWalls = (w.get j).switchWalls := by
      subst v
      simp only [reverseWord, List.get_eq_getElem, List.getElem_map, List.getElem_reverse,
        Junction.switchWalls_reverseTurn]
      congr 2
      change w.length - 1 - j.rev.val = j.val
      rw [Fin.val_rev]
      have := j.isLt
      omega
    have coord (j : Fin w.length) : xs (markerPoint (r j)) = f (x (markerPoint j)) := by
      have col : markerPoint (r j) = (e j.succ).succ := by
        apply Fin.ext
        simp only [markerPoint, Fin.val_castSucc, Fin.val_succ, index, r, reverseIndex,
          Equiv.trans_apply, Fin.revPerm_apply, finCongr_apply, Fin.val_cast, Fin.val_rev]
      rw [col]
      exact congrArg (fun item : Nat × Nat × Nat => item.2.2) (same j.succ)
    have rayMap : (raysAt x line).map r.toEmbedding = raysAt xs (f line) := by
      ext j
      obtain ⟨i, rfl⟩ := r.surjective j
      simp only [Finset.mem_map_equiv, Equiv.symm_apply_apply, mem_raysAt, label i, coord i]
      apply and_congr_right
      intro _
      have point := within (markerPoint i)
      cases mirror
      · simp [f, reverseX]
      · simp only [f, reverseX, ite_true]
        omega
    rw [← rayMap, Finset.card_map]

/-- A wall order can be read backwards while preserving overlap nestings
under the corresponding reversal of the drawing. -/
theorem exists_layout_of_reversed_nesting
    {w v : List Junction} {x : WordPoint w → Nat} {h : RunIndex w → Nat}
    {xs : WordPoint v → Nat} {hs : RunIndex v → Nat} {phase : Bool}
    (read : v = reverseWord w) (e : Gap w → Gap v)
    (index : ∀ g, (e g).val = w.length - g.val)
    (height : ∀ g, hs (gapRun v (e g)) = h (gapRun w g))
    (overlap : ∀ g k, GapOverlap x g k → GapOverlap xs (e g) (e k))
    (layout : TunnelWallOrder phase v.get) (nesting : RespectsTunnelNesting layout xs hs)
    (first : Bool) :
    ∃ out : TunnelWallOrder first w.get, RespectsTunnelNesting out x h := by
  have back : reverseWord v = w := (congrArg reverseWord read).trans (reverseWord_reverseWord w)
  obtain ⟨out, ranks⟩ := exists_reverseWord_with_ranks layout back
  have length : v.length = w.length := (congrArg List.length read).trans (reverseWord_length w)
  have same (side : Bool) (g : Gap w) :
      (out.wallRank (side, g)).val = (layout.wallRank (side, e g)).val := by
    have col : (e g).rev.cast (congrArg (· + 1) length) = g := by
      apply Fin.ext
      simp only [Fin.val_cast, Fin.val_rev, index, length]
      have bound := g.isLt
      omega
    simpa only [col] using ranks side (e g)
  have compatible : RespectsTunnelNesting out x h := by
    intro g k lower cross
    have inside := nesting (e g) (e k) (by rwa [height g, height k]) (overlap g k cross)
    simpa only [InsideTunnel, wallInterval, same] using inside
  let endPhase := tunnelPhase phase v.get (Fin.last v.length)
  by_cases eq : first = endPhase
  · exact eq.symm ▸ ⟨out, compatible⟩
  · have flip : first = !endPhase := by cases first <;> cases value : endPhase <;> simp_all
    exact flip.symm ▸ ⟨out.flip, fun g k lower cross =>
      (out.inside_flip_iff g k).mpr (compatible g k lower cross)⟩


set_option maxHeartbeats 470000 in
/-- Reverse the traversal at a two-ray separator and transport the
resulting compatible wall order back to the original drawing. -/
private theorem exists_layout_after_excursion_reversal {w : List Junction}
    {x : WordPoint w → Nat} {h : RunIndex w → Nat} {line : Nat}
    (separator : DiagramSeparator x line) (two : (raysAt x line).card = 2)
    (order : WordDrawingOrder x h)
    (checked : check (drawWord x h) = true)
    (excursion : TwoRayExcursion (drawWord x h) line)
    (solveReversed : ∀ {v : List Junction} {xs : WordPoint v → Nat} {hs : RunIndex v → Nat} {atX : Nat},
      WordDrawingOrder xs hs → Function.Injective hs → check (drawWord xs hs) = true →
      DiagramSeparator xs atX → (raysAt xs atX).card = 2 →
      ∀ shape : TwoRayExcursion (drawWord xs hs) atX,
        drawingSize v = drawingSize w →
        shape.entering.height = excursion.leaving.height →
        shape.leaving.height = excursion.entering.height →
        (excursion.entering.forward ≠ ((drawWord x h).getLast?.map Run.forward).getD false →
          shape.entering.forward = true) →
        ∃ layout : TunnelWallOrder false v.get, RespectsTunnelNesting layout xs hs)
    (first : Bool) :
    ∃ layout : TunnelWallOrder first w.get, RespectsTunnelNesting layout x h := by
  classical
  let runs := drawWord x h
  let valid := RunConditions.of_check checked
  have nonempty : runs ≠ [] := fun eq => by rw [show drawWord x h = [] from eq] at checked; contradiction
  let last := runs.getLast nonempty
  let mirror := last.forward
  have final : runs.dropLast ++ [last] = runs := List.dropLast_append_getLast nonempty
  have ends : (runs.getLast?.map Run.forward).getD false = mirror := by
    rw [List.getLast?_eq_some_getLast nonempty]
    rfl
  let bound := max line (max (Finset.univ.sup x) ((abscissas runs).toFinset.sup id))
  let atX := reverseX bound mirror
  let replace := reverseRun bound mirror
  have lineBound : line ≤ bound := le_max_left _ _
  have pointBound (p : WordPoint w) : x p ≤ bound :=
    (Finset.le_sup (Finset.mem_univ p)).trans ((le_max_left _ _).trans (le_max_right _ _))
  have within (r : Run) (mem : r ∈ runs) (p : Nat) (pt : p ∈ r.points) : p ≤ bound :=
    (Finset.le_sup (f := id) (List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨r, mem, pt⟩))).trans
      ((le_max_right _ _).trans (le_max_right _ _))
  have limits (r : Run) (mem : r ∈ runs) : r.left ≤ bound ∧ r.right ≤ bound := by
    have start := within r mem r.start (by simp [Run.points])
    have finish := within r mem r.finish (by simp [Run.points])
    exact ⟨(min_le_left _ _).trans start, max_le start finish⟩
  have geometry (r : Run) (mem : r ∈ runs) :=
    reverseRun_bounds_and_direction r bound mirror (within r mem r.start (by simp [Run.points]))
      (within r mem r.finish (by simp [Run.points])) (List.all_eq_true.mp valid.ordered r mem)
  let rev := reverseRuns runs bound mirror
  let v := word rev
  have checkedReverse : check rev = true := by
    unfold rev
    rw [← final]
    exact check_reverseRuns_of_last (final.symm ▸ within) (final.symm ▸ RunConnections.of_check checked)
      (final.symm ▸ valid)
  have read : v = reverseWord w := (word_reverseRuns_of_conditions bound mirror valid).trans
    (congrArg reverseWord (word_drawWord_of_order order))
  obtain ⟨xs, hs, ord, inj, stations, drawn⟩ := exists_indexed_drawing_of_check checkedReverse
  have ⟨e, index, levels, bounds, count⟩ := indexed_reverseRuns_geometry order ord drawn read pointBound
  have sep : DiagramSeparator xs (atX line) := by
    refine ⟨ord.gaps, fun p => ?_⟩
    obtain ⟨g, rfl⟩ := e.surjective p
    have here := bounds g
    have original := separator.separated g
    have left := pointBound (gapLeft w g)
    have right := pointBound (gapRight w g)
    cases eq : mirror <;> simp [atX, reverseX, eq] at here ⊢
    · rwa [here.1, here.2]
    · omega
  have rays := (count line lineBound).trans two
  have fresh : atX line ∉ stationAbscissas (drawWord xs hs) := by
    obtain ⟨j, member⟩ := Finset.card_pos.mp (by rw [rays]; decide)
    obtain ⟨ray, atLine⟩ := mem_raysAt.mp member
    rw [drawWord_stations]
    intro equal
    obtain ⟨p, station, eq⟩ := List.mem_map.mp equal
    have isStation := mem_stationIndices_iff.mp station
    exact markerPoint_not_station ((switchWalls_eq_isRay j).symm.trans ray)
      ((stations isStation (eq.trans atLine.symm)) ▸ isStation)
  have reversed :
      ∃ shape : TwoRayExcursion (drawWord xs hs) (atX line),
        shape.entering.height = excursion.leaving.height ∧ shape.leaving.height = excursion.entering.height ∧
        (excursion.entering.forward ≠ (runs.getLast?.map Run.forward).getD false → shape.entering.forward = true) := by
    obtain ⟨pre, middle, post, a, b, split, aCross, bCross, apart, _⟩ := excursion
    have split : runs = pre ++ a :: (middle ++ b :: post) := split
    have aMem : a ∈ runs := split.symm ▸ (by simp : a ∈ pre ++ a :: (middle ++ b :: post))
    have bMem : b ∈ runs := split.symm ▸ (by simp : b ∈ pre ++ a :: (middle ++ b :: post))
    have opposite := (runs_on_sides_of_two_crossings (split ▸ checked) aCross bCross apart).1
    have bDir (heading : a.forward ≠ (runs.getLast?.map Run.forward).getD false) :
        (replace b).forward = true := by
      have aDir : a.forward ≠ mirror := ends ▸ heading
      change (reverseRun bound mirror b).forward = true
      rw [(geometry b bMem).2]
      have back : b.forward = mirror := by
        cases eq : mirror <;> cases aDir' : a.forward <;> cases bDir' : b.forward <;>
          simp [eq, aDir', bDir'] at aDir opposite ⊢
      rw [back]
      cases mirror <;> rfl
    let before := post.reverse.map replace
    let inside := middle.reverse.map replace
    let after := pre.reverse.map replace
    have parts : drawWord xs hs = before ++ replace b :: (inside ++ replace a :: after) := by
      rw [drawn]
      change reverseRuns runs bound mirror = _
      rw [split]
      simp [reverseRuns, before, inside, after, replace, List.reverse_append, List.reverse_cons,
        List.map_append, List.append_assoc]
    have boundary (r : Run) (mem : r ∈ runs) : (replace r).left < atX line ∧ atX line < (replace r).right ↔
        r.left < line ∧ line < r.right := by
      obtain ⟨lo, hi⟩ := limits r mem
      have eq := (geometry r mem).1
      change ((replace r).left, (replace r).right) = _ at eq
      cases flag : mirror <;> simp [atX, reverseX, flag] at eq ⊢ <;> omega
    have disjoint (s : Run) (mem : s ∈ before ++ inside ++ after) :
        s.right < atX line ∨ atX line < s.left := by
      obtain ⟨r, source, rfl⟩ : ∃ r ∈ pre ++ middle ++ post, replace r = s := by
        simp only [before, inside, after, ← List.map_append] at mem
        obtain ⟨r, rm, eq⟩ := List.mem_map.mp mem
        exact ⟨r, by simpa only [List.mem_append, List.mem_reverse, or_comm, or_left_comm, or_assoc] using rm, eq⟩
      have old : r ∈ runs := by rw [split]; simp only [List.mem_append, List.mem_cons] at source ⊢; tauto
      have side := apart r source
      obtain ⟨lo, hi⟩ := limits r old
      have eq := (geometry r old).1
      change ((replace r).left, (replace r).right) = _ at eq
      cases flag : mirror <;> simp [atX, reverseX, flag] at eq ⊢ <;> omega
    exact ⟨⟨before, inside, after, replace b, replace a, parts,
      (boundary b bMem).mpr bCross, (boundary a aMem).mpr aCross, disjoint, fresh⟩, rfl, rfl, bDir⟩
  have size : drawingSize v = drawingSize w := by
    simp [read, drawingSize, reverseWord, List.countP_map, Function.comp_def]
  obtain ⟨shape, enter, leave, direction⟩ := reversed
  obtain ⟨layout, nesting⟩ := solveReversed ord inj (drawn.symm ▸ checkedReverse) sep rays shape size
    enter leave direction
  have overlaps (g k : Gap w) (overlap : GapOverlap x g k) : GapOverlap xs (e g) (e k) := by
    have gData := bounds g
    have kData := bounds k
    have gLeft := pointBound (gapLeft w g)
    have gRight := pointBound (gapRight w g)
    have kLeft := pointBound (gapLeft w k)
    have kRight := pointBound (gapRight w k)
    cases flag : mirror <;> simp [GapOverlap, reverseX, flag] at gData kData overlap ⊢ <;> omega
  exact exists_layout_of_reversed_nesting read e index levels overlaps layout nesting first

/-- Reverse a falling return whose entering run and final run point in
opposite directions. Normalizing the reversed drawing makes the return
rise towards the right. -/
theorem exists_layout_of_falling_excursion_by_reversal {w : List Junction}
    {x : WordPoint w → Nat} {h : RunIndex w → Nat} {line : Nat}
    (separator : DiagramSeparator x line) (two : (raysAt x line).card = 2)
    (order : WordDrawingOrder x h)
    (checked : check (drawWord x h) = true)
    (excursion : TwoRayExcursion (drawWord x h) line)
    (heading : excursion.entering.forward ≠ ((drawWord x h).getLast?.map Run.forward).getD false)
    (fall : excursion.leaving.height < excursion.entering.height)
    (smaller : ∀ u : List Junction, drawingSize u + 2 ≤ drawingSize w → CompatibleDrawingOrders u)
    (first : Bool) :
    ∃ layout : TunnelWallOrder first w.get, RespectsTunnelNesting layout x h := by
  apply exists_layout_after_excursion_reversal separator two order checked excursion _ first
  intro v xs hs atX ord inj valid cut rays shape size enter leave direction
  have rise : shape.entering.height < shape.leaving.height := by rwa [enter, leave]
  have rising : HasRisingRightExcursion xs hs := ⟨atX, cut, rays, shape, direction heading, rise⟩
  exact rising.exists_layout ord inj valid (fun u bound => smaller u (bound.trans_eq size)) false

def spaceForTurn : Run → Run :=
  Run.reindex (fun x => 3 * x) (fun h => 2 * h + 1)

def shortWestRun (r : Run) : Run :=
  ⟨3 * r.finish, if r.forward then 3 * r.finish - 1 else 3 * r.finish + 1, 2 * r.height + 2, []⟩

theorem spaceForTurn_bounds (r : Run) :
    (spaceForTurn r).left = 3 * r.left ∧ (spaceForTurn r).right = 3 * r.right ∧
    (spaceForTurn r).forward = r.forward := by
  constructor
  · change min (3 * r.start) (3 * r.finish) = 3 * min r.start r.finish
    omega
  constructor
  · change max (3 * r.start) (3 * r.finish) = 3 * max r.start r.finish
    omega
  · simp [spaceForTurn, Run.reindex, Run.forward]

theorem shortWestRun_forward (r : Run) : (shortWestRun r).forward = !r.forward := by
  have finish : (shortWestRun r).finish = (if r.forward then 3 * r.finish - 1 else 3 * r.finish + 1) := rfl
  change decide (3 * r.finish < (shortWestRun r).finish) = !r.forward
  cases heading : r.forward <;> simp [finish, heading]

theorem shortWestRun_apart {r : Run} {line : Nat} (different : r.finish ≠ line) :
    (shortWestRun r).right < 3 * line ∨ 3 * line < (shortWestRun r).left := by
  have endAt : (shortWestRun r).finish = (if r.forward then 3 * r.finish - 1 else 3 * r.finish + 1) := rfl
  change max (3 * r.finish) (shortWestRun r).finish < 3 * line ∨
    3 * line < min (3 * r.finish) (shortWestRun r).finish
  cases heading : r.forward <;> simp only [endAt, heading, Bool.false_eq_true, ite_false, ite_true] <;>
    omega

private theorem scaled_columnData {w : List Junction} {x : WordPoint w → Nat} {h : RunIndex w → Nat}
    (order : WordDrawingOrder x h) :
    columnData ((drawWord x h).map spaceForTurn) =
      (columnData (drawWord x h)).map (fun (level, p, q) => (2 * level + 1, 3 * p, 3 * q)) := by
  let f (x : Nat) := 3 * x
  let g (h : Nat) := 2 * h + 1
  have ord : WordDrawingOrder (f ∘ x) (g ∘ h) := by
    constructor
    · intro p
      have width := order.gaps p
      dsimp [f]
      omega
    · intro j letter
      have low := order.east j letter
      dsimp [g]
      omega
    · intro j letter
      have low := order.west j letter
      dsimp [g]
      omega
  have scaled : columnData (drawWord (f ∘ x) (g ∘ h)) =
      (List.finRange (w.length + 1)).map (fun p => (g (h (gapRun w p)), f (x p.castSucc), f (x p.succ))) :=
    (Segment.all_traversalData _).trans (drawWord_traversalData ord)
  have unscaled : columnData (drawWord x h) =
      (List.finRange (w.length + 1)).map (fun p => (h (gapRun w p), x p.castSucc, x p.succ)) :=
    (Segment.all_traversalData _).trans (drawWord_traversalData order)
  calc
    _ = columnData (drawWord (f ∘ x) (g ∘ h)) := congrArg columnData (drawWord_reindex x h f g).symm
    _ = _ := by rw [unscaled, List.map_map]; exact scaled

private theorem append_columnData (a b : List Run) :
    columnData (a ++ b) = columnData a ++ columnData b := by
  change ((Segment.all (a ++ b)).map (fun s => (s.run.height, s.traversalEndpoints))) =
    (Segment.all a).map (fun s => (s.run.height, s.traversalEndpoints)) ++
      (Segment.all b).map (fun s => (s.run.height, s.traversalEndpoints))
  simp only [Segment.all_traversalData, List.flatMap_append]


theorem indexed_shortWest_geometry {w v : List Junction}
    {x : WordPoint w → Nat} {h : RunIndex w → Nat}
    {xs : WordPoint v → Nat} {hs : RunIndex v → Nat}
    (order : WordDrawingOrder x h) (ord : WordDrawingOrder xs hs) (r : Run)
    (draw : drawWord xs hs = (drawWord x h).map spaceForTurn ++ [shortWestRun r])
    (read : v = w ++ [.west]) :
    ∃ interval : JunctionInterval v.length w.length,
      interval.start = 0 ∧ interval.letters v.get = w.get ∧
      (∀ g, hs (gapRun v (interval.gap g)) = 2 * h (gapRun w g) + 1) ∧
      (∀ g, xs (gapLeft v (interval.gap g)) = 3 * x (gapLeft w g) ∧
        xs (gapRight v (interval.gap g)) = 3 * x (gapRight w g)) ∧
      (xs (gapLeft v (Fin.last v.length)) = (shortWestRun r).left ∧
        xs (gapRight v (Fin.last v.length)) = (shortWestRun r).right) ∧
      ∀ line, (raysAt xs (3 * line)).card = (raysAt x line).card := by
  classical
  subst v
  let v := w ++ [.west]
  let interval : JunctionInterval v.length w.length := ⟨0, by simp [v]⟩
  let cap := shortWestRun r
  let original := (columnData (drawWord x h)).map (fun (level,p,q) => (2 * level + 1, 3 * p, 3 * q))
  have len : original.length = w.length + 1 := by
    have length := congrArg List.length ((Segment.all_traversalData (drawWord x h)).trans
      (drawWord_traversalData order))
    simpa [original, columnData] using length
  have sameData : columnData (drawWord xs hs) = original ++ [(cap.height, cap.start, cap.finish)] := by
    have lastData : columnData [cap] = [(cap.height, cap.start, cap.finish)] := by
      change (Segment.all [cap]).map (fun s => (s.run.height, s.traversalEndpoints)) = _
      rw [Segment.all_traversalData]
      rfl
    rw [draw, append_columnData, scaled_columnData order]
    exact congrArg (original ++ ·) lastData
  have same (g : Gap w) :
      (hs (gapRun v (interval.gap g)), xs (interval.gap g).castSucc, xs (interval.gap g).succ) =
        (2 * h (gapRun w g) + 1, 3 * x g.castSucc, 3 * x g.succ) := by
    have eq := congrArg (fun data : List (Nat × Nat × Nat) => data[(interval.gap g).val]?) sameData
    have index : (interval.gap g).val = g.val := Nat.zero_add _
    have lt : g.val < original.length := len.symm ▸ g.isLt
    rw [columnDataAtGap ord, index, List.getElem?_append_left lt] at eq
    change _ = ((columnData (drawWord x h)).map _)[g.val]? at eq
    rw [List.getElem?_map, columnDataAtGap order] at eq
    exact Option.some.inj eq
  have final : (hs (gapRun v (Fin.last v.length)), xs (Fin.last v.length).castSucc, xs (Fin.last v.length).succ) =
      (cap.height, cap.start, cap.finish) := by
    have eq := congrArg (fun data : List (Nat × Nat × Nat) => data[v.length]?) sameData
    have size : v.length = original.length := by simp [v, len]
    have index : (Fin.last v.length).val = v.length := rfl
    have zero : v.length - original.length = 0 := Nat.sub_eq_zero_of_le size.le
    rw [← index, columnDataAtGap ord, index, List.getElem?_append_right size.ge, zero] at eq
    exact Option.some.inj eq
  have label (j : Fin w.length) : v.get (interval.junction j) = w.get j := by
    change v[(interval.junction j).val] = w[j.val]
    have index : (interval.junction j).val = j.val := Nat.zero_add _
    simp only [index, v, List.getElem_append_left j.isLt]
  refine ⟨interval, rfl, funext label, fun g => congrArg Prod.fst (same g), ?_, ?_, ?_⟩
  · intro g
    obtain ⟨left, right⟩ := gap_endpoints_min_max order g
    obtain ⟨newLeft, newRight⟩ := gap_endpoints_min_max ord (interval.gap g)
    obtain ⟨start, finish⟩ := Prod.mk.inj (congrArg Prod.snd (same g))
    change xs (interval.gap g).castSucc = 3 * x g.castSucc at start
    change xs (interval.gap g).succ = 3 * x g.succ at finish
    rw [← newLeft, ← newRight, start, finish, ← left, ← right]
    omega
  · obtain ⟨left, right⟩ := gap_endpoints_min_max ord (Fin.last v.length)
    obtain ⟨start, finish⟩ := Prod.mk.inj (congrArg Prod.snd final)
    change xs (Fin.last v.length).castSucc = cap.start at start
    change xs (Fin.last v.length).succ = cap.finish at finish
    rw [← left, ← right, start, finish]
    exact ⟨rfl, rfl⟩
  · intro line
    let embed : Fin w.length ↪ Fin v.length :=
      ⟨interval.junction, fun _ _ eq => Fin.ext (Nat.add_left_cancel (congrArg Fin.val eq))⟩
    have marker (j : Fin w.length) : xs (markerPoint (embed j)) = 3 * x (markerPoint j) := by
      have atMarker := congrArg (fun triple : Nat × Nat × Nat => triple.2.1) (same j.succ)
      change xs (markerPoint (interval.junction j)) = 3 * x (markerPoint j)
      simpa only [markerPoint, interval.gap_succ] using atMarker
    have mapRay : (raysAt x line).map embed = raysAt xs (3 * line) := by
      ext j
      by_cases within : j.val < w.length
      · let i : Fin w.length := ⟨j.val, within⟩
        have eq : j = embed i := Fin.ext (Nat.zero_add _).symm
        rw [eq, Finset.mem_map, mem_raysAt, marker i]
        change (∃ a ∈ raysAt x line, embed a = embed i) ↔
          (v.get (interval.junction i)).switchWalls = true ∧ 3 * x (markerPoint i) = 3 * line
        rw [label i]
        simp only [Function.Embedding.apply_eq_iff_eq, exists_eq_right, mem_raysAt]
        constructor <;> intro ⟨ray, coord⟩ <;> exact ⟨ray, by omega⟩
      · have index : j.val = w.length := by have := j.isLt; simp [v] at this; omega
        have noRay : (v.get j).switchWalls = false := by
          change v[j.val].switchWalls = false
          have letter : v[j.val] = .west := by simp [v, index]
          rw [letter]
          rfl
        rw [Finset.mem_map, mem_raysAt, noRay]
        simp only [Bool.false_eq_true, false_and, iff_false]
        rintro ⟨i, _, same⟩
        have eq : (embed i).val = j.val := congrArg Fin.val same
        have index : (embed i).val = i.val := Nat.zero_add _
        rw [index] at eq
        exact within (eq ▸ i.isLt)
    rw [← mapRay, Finset.card_map]


theorem separator_avoids_stations_at_ray {w : List Junction}
    {x : WordPoint w → Nat} {h : RunIndex w → Nat} {line : Nat}
    (stations : ∀ {s t}, IsStation w s → x s = x t → s = t)
    (rayPresent : (raysAt x line).Nonempty) :
    line ∉ stationAbscissas (drawWord x h) := by
  obtain ⟨j, member⟩ := rayPresent
  obtain ⟨ray, atLine⟩ := mem_raysAt.mp member
  rw [drawWord_stations]
  intro equal
  obtain ⟨p, station, eq⟩ := List.mem_map.mp equal
  have isStation := mem_stationIndices_iff.mp station
  exact markerPoint_not_station ((switchWalls_eq_isRay j).symm.trans ray)
    ((stations isStation (eq.trans atLine.symm)) ▸ isStation)

theorem exists_layout_of_compatible_prefix {w v : List Junction}
    {x : WordPoint w → Nat} {h : RunIndex w → Nat}
    {xs : WordPoint v → Nat} {hs : RunIndex v → Nat} {first : Bool}
    (interval : JunctionInterval v.length w.length)
    (starts : interval.start = 0) (letters : interval.letters v.get = w.get)
    (levels : ∀ g, hs (gapRun v (interval.gap g)) = 2 * h (gapRun w g) + 1)
    (bounds : ∀ g, xs (gapLeft v (interval.gap g)) = 3 * x (gapLeft w g) ∧
      xs (gapRight v (interval.gap g)) = 3 * x (gapRight w g))
    (layout : TunnelWallOrder first v.get) (nesting : RespectsTunnelNesting layout xs hs) :
    ∃ out : TunnelWallOrder first w.get, RespectsTunnelNesting out x h := by
  classical
  let retained := PartialWallOrder.restrict layout interval.columns
  let restricted := interval.restrictPartialWallOrder retained
  obtain ⟨out, compare⟩ := restricted.complete (fun g => Finset.mem_univ g)
  have phase : tunnelPhase first v.get (interval.gap 0) = first := by
    have zero : interval.gap 0 = 0 := Fin.ext (by
      change interval.start + 0 = 0
      simpa using starts)
    rw [zero, tunnelPhase_zero]
  have compatible :
      ∀ g k : Gap w, h (gapRun w g) < h (gapRun w k) → GapOverlap x g k →
        InsideTunnel (wallInterval out.wallRank g) (wallInterval out.wallRank k) := by
    intro g k lower overlap
    have inside := nesting (interval.gap g) (interval.gap k)
      (by rw [levels g, levels k]; omega)
      (by
        unfold GapOverlap
        rw [(bounds g).1, (bounds g).2, (bounds k).1, (bounds k).2]
        exact ⟨by have l := overlap.1; omega, by have l := overlap.2; omega⟩)
    exact ⟨(compare (Finset.mem_univ _) (Finset.mem_univ _)).mpr inside.1,
      (compare (Finset.mem_univ _) (Finset.mem_univ _)).mpr inside.2⟩
  have result : ∃ layout : TunnelWallOrder (tunnelPhase first v.get (interval.gap 0)) (interval.letters v.get),
      ∀ g k : Gap w, h (gapRun w g) < h (gapRun w k) → GapOverlap x g k →
        InsideTunnel (wallInterval layout.wallRank g) (wallInterval layout.wallRank k) :=
    ⟨out, compatible⟩
  rw [phase, letters] at result
  exact result

set_option maxHeartbeats 550000 in
/-- A falling two-ray return can use reversal directly or after adding a
west turn at the final station. Both caps still decrease the original
induction size. -/
theorem exists_layout_of_falling_excursion {w : List Junction}
    {x : WordPoint w → Nat} {h : RunIndex w → Nat} {line : Nat}
    (separator : DiagramSeparator x line) (two : (raysAt x line).card = 2)
    (order : WordDrawingOrder x h) (checked : check (drawWord x h) = true)
    (excursion : TwoRayExcursion (drawWord x h) line)
    (fall : excursion.leaving.height < excursion.entering.height)
    (smaller : ∀ u : List Junction, drawingSize u < drawingSize w → CompatibleDrawingOrders u)
    (first : Bool) :
    ∃ layout : TunnelWallOrder first w.get, RespectsTunnelNesting layout x h := by
  classical
  let runs := drawWord x h
  have nonempty : runs ≠ [] := fun eq => by rw [show drawWord x h = [] from eq] at checked; contradiction
  let last := runs.getLast nonempty
  have final : runs.dropLast ++ [last] = runs := List.dropLast_append_getLast nonempty
  have ends : (runs.getLast?.map Run.forward).getD false = last.forward := by
    rw [List.getLast?_eq_some_getLast nonempty]
    rfl
  by_cases direct : excursion.entering.forward ≠ last.forward
  · exact exists_layout_of_falling_excursion_by_reversal separator two order checked excursion
      (ends.symm ▸ direct) fall (fun u le => smaller u (by omega)) first
  have aligned : excursion.entering.forward = last.forward := not_ne_iff.mp direct
  let cap := shortWestRun last
  let padded := runs.map spaceForTurn ++ [cap]
  let v := word padded
  have checkedPadded : check padded = true ∧ v = w ++ [.west] := by
    have original : check (runs.dropLast ++ [last]) = true := final.symm ▸ checked
    have extra := check_append_short_west original
    have eq : runs.dropLast ++ [last] = drawWord x h := final
    simpa [eq, padded, v, cap, spaceForTurn, shortWestRun, word_drawWord_of_order order] using extra
  obtain ⟨valid, read⟩ := checkedPadded
  obtain ⟨xs, hs, ord, inj, stations, drawn⟩ := exists_indexed_drawing_of_check valid
  obtain ⟨interval, start, letters, levels, bounds, capBounds, counts⟩ :=
    indexed_shortWest_geometry order ord last drawn read
  have capApart : cap.right < 3 * line ∨ 3 * line < cap.left := by
    apply shortWestRun_apart
    intro eq
    have fresh := excursion.fresh
    apply fresh
    change line ∈ stationAbscissas runs
    rw [← final]
    exact List.mem_append_right _ (List.mem_map.mpr ⟨last, by simp, eq⟩)
  have sep : DiagramSeparator xs (3 * line) := by
    refine ⟨ord.gaps, fun q => ?_⟩
    by_cases old : q.val ≤ w.length
    · let g : Gap w := ⟨q.val, by omega⟩
      have eq : q = interval.gap g := Fin.ext (by
        change q.val = interval.start + q.val
        simp [start])
      rw [eq, (bounds g).1, (bounds g).2]
      exact (separator.separated g).imp (fun le => by omega) (fun le => by omega)
    · have length := congrArg List.length read
      simp only [List.length_append, List.length_singleton] at length
      have eq : q = Fin.last v.length := Fin.ext (by
        change q.val = v.length
        have qBound : q.val < v.length + 1 := q.isLt
        omega)
      rw [eq, capBounds.1, capBounds.2]
      exact capApart.imp Nat.le_of_lt Nat.le_of_lt
  have rays := (counts line).trans two
  have fresh := separator_avoids_stations_at_ray (h := hs) (fun {_ _} => stations)
    (Finset.card_pos.mp (by rw [rays]; decide))
  have paddedExcursion :
      ∃ shape : TwoRayExcursion (drawWord xs hs) (3 * line),
        shape.entering.forward ≠ ((drawWord xs hs).getLast?.map Run.forward).getD false ∧
          shape.leaving.height < shape.entering.height := by
    obtain ⟨pre, middle, post, a, b, split, aCross, bCross, apart, _⟩ := excursion
    have split : runs = pre ++ a :: (middle ++ b :: post) := split
    let before := pre.map spaceForTurn
    let inside := middle.map spaceForTurn
    let after := post.map spaceForTurn ++ [cap]
    have parts : drawWord xs hs = before ++ spaceForTurn a :: (inside ++ spaceForTurn b :: after) := by
      rw [drawn]
      change runs.map spaceForTurn ++ [cap] = _
      rw [split]
      simp [before, inside, after, List.map_append, List.append_assoc]
    have boundary (r : Run) (cross : r.left < line ∧ line < r.right) :
        (spaceForTurn r).left < 3 * line ∧ 3 * line < (spaceForTurn r).right := by
      rw [(spaceForTurn_bounds r).1, (spaceForTurn_bounds r).2.1]
      omega
    have disjoint (r : Run) (mem : r ∈ before ++ inside ++ after) :
        r.right < 3 * line ∨ 3 * line < r.left := by
      have eq : before ++ inside ++ after = (pre ++ middle ++ post).map spaceForTurn ++ [cap] := by
        simp [before, inside, after, List.map_append, List.append_assoc]
      rw [eq, List.mem_append] at mem
      rcases mem with earlier | tip
      · obtain ⟨s, source, rfl⟩ := List.mem_map.mp earlier
        rw [(spaceForTurn_bounds s).1, (spaceForTurn_bounds s).2.1]
        exact (apart s source).imp (fun lt => by omega) (fun lt => by omega)
      · obtain rfl := List.mem_singleton.mp tip
        exact capApart
    refine ⟨⟨before, inside, after, spaceForTurn a, spaceForTurn b, parts,
      boundary a aCross, boundary b bCross, disjoint, fresh⟩, ?_, ?_⟩
    · change (spaceForTurn a).forward ≠ ((drawWord xs hs).getLast?.map Run.forward).getD false
      rw [(spaceForTurn_bounds a).2.2, aligned, drawn]
      change last.forward ≠ ((runs.map spaceForTurn ++ [cap]).getLast?.map Run.forward).getD false
      simp [cap, shortWestRun_forward]
    · change 2 * b.height + 1 < 2 * a.height + 1
      have lt : b.height < a.height := fall
      omega
  obtain ⟨shape, heading, drops⟩ := paddedExcursion
  have size : drawingSize v = drawingSize w + 1 := by
    simp [read, drawingSize, Junction.switchWalls, Nat.add_right_comm]
  obtain ⟨layout, nesting⟩ := exists_layout_of_falling_excursion_by_reversal sep rays ord (drawn.symm ▸ valid)
    shape heading drops (fun u le => smaller u (by
      change drawingSize u + 2 ≤ drawingSize v at le
      omega)) first
  exact exists_layout_of_compatible_prefix interval start letters levels bounds layout nesting

/-- A two-ray separator can be handled inside the size induction for
either direction and either relative height of its crossing runs. -/
theorem exists_layout_of_two_ray_separator {w : List Junction}
    {x : WordPoint w → Nat} {h : RunIndex w → Nat} {line : Nat}
    (separator : DiagramSeparator x line) (two : (raysAt x line).card = 2)
    (order : WordDrawingOrder x h) (injective : Function.Injective h)
    (stations : ∀ {s t}, IsStation w s → x s = x t → s = t)
    (checked : check (drawWord x h) = true)
    (smaller : ∀ u : List Junction, drawingSize u < drawingSize w → CompatibleDrawingOrders u)
    (first : Bool) :
    ∃ layout : TunnelWallOrder first w.get, RespectsTunnelNesting layout x h := by
  obtain ⟨excursion⟩ := separator.exists_twoRayExcursion order injective (fun {_ _} => stations) checked two
  have different : excursion.entering.height ≠ excursion.leaving.height := by
    obtain ⟨pre, middle, post, a, b, split, _, _, _, _⟩ := excursion
    have nd := heights_nodup_of_check (split ▸ checked)
    simp only [List.map_append, List.map_cons, List.nodup_append, List.nodup_cons] at nd
    exact fun eq => nd.2.1.1 (List.mem_append_right _ (List.mem_cons.mpr (Or.inl eq)))
  rcases lt_or_gt_of_ne different with rise | fall
  · by_cases right : excursion.entering.forward = true
    · have rising : HasRisingRightExcursion x h := ⟨line, separator, two, excursion, right, rise⟩
      exact rising.exists_layout order injective checked (fun u le => smaller u (by omega)) first
    · apply exists_layout_after_excursion_reversal separator two order checked excursion _ first
      intro v xs hs atX ord inj valid cut rays shape size enter leave _
      have drops : shape.leaving.height < shape.entering.height := by rwa [enter, leave]
      exact exists_layout_of_falling_excursion cut rays ord valid shape drops
        (fun u less => smaller u (less.trans_eq size)) false
  · exact exists_layout_of_falling_excursion separator two order checked excursion fall smaller first

/-- The residual construction in the size induction concerns drawings
without an interior single-gap cut or a two-ray separator. -/
def RemainingCutFreeDrawingOrders (w : List Junction) : Prop :=
  ∀ (x : WordPoint w → Nat) (h : RunIndex w → Nat),
    WordDrawingOrder x h → Function.Injective h →
    (∀ {s t}, IsStation w s → x s = x t → s = t) →
    check (drawWord x h) = true →
    (∀ g : Gap w, 0 < g.val → g.val < w.length → ¬ Nonempty (CeilingCut x g)) →
    (∀ line, DiagramSeparator x line → (raysAt x line).card ≠ 2) →
    ∀ first, ∃ layout : TunnelWallOrder first w.get, RespectsTunnelNesting layout x h

theorem compatibleDrawingOrders_of_refined_remaining_cut_free_induction
    (step : ∀ (w : List Junction),
      (∀ u : List Junction, drawingInductionSize u < drawingInductionSize w → CompatibleDrawingOrders u) →
      RemainingCutFreeDrawingOrders w) :
    ∀ w, CompatibleDrawingOrders w := by
  apply compatibleDrawingOrders_of_refined_cut_free_induction
  intro w smaller x h order injective stations checked noCut first
  classical
  have ih (u : List Junction) (less : drawingSize u < drawingSize w) : CompatibleDrawingOrders u :=
    smaller u (drawingInductionSize_lt_of_drawingSize_lt less)
  by_cases separator : ∃ line, DiagramSeparator x line ∧ (raysAt x line).card = 2
  · obtain ⟨_, cut, rays⟩ := separator
    exact exists_layout_of_two_ray_separator cut rays order injective (fun {_ _} => stations) checked ih first
  · exact step w smaller x h order injective (fun {_ _} => stations) checked noCut
      (fun line cut rays => separator ⟨line, cut, rays⟩) first

theorem compatibleDrawingOrders_of_remaining_cut_free_induction
    (step : ∀ (w : List Junction),
      (∀ u : List Junction, drawingSize u < drawingSize w → CompatibleDrawingOrders u) →
      RemainingCutFreeDrawingOrders w) :
    ∀ w, CompatibleDrawingOrders w :=
  compatibleDrawingOrders_of_refined_remaining_cut_free_induction
    (fun w prior => step w (fun u lt => prior u (drawingInductionSize_lt_of_drawingSize_lt lt)))

theorem solveAssignment_sound_of_remaining_cut_free_induction
    (step : ∀ (w : List Junction),
      (∀ u : List Junction, drawingSize u < drawingSize w → CompatibleDrawingOrders u) →
      RemainingCutFreeDrawingOrders w) :
    ∀ {n : Nat} (mv : Assignment (n + 1)), solveAssignment mv = true → FlatFoldable mv :=
  solveAssignment_sound_of_compatible_drawing_orders (compatibleDrawingOrders_of_remaining_cut_free_induction step)

/-- After handling single-gap cuts and two-ray separators, the component
obligation only concerns components with at least five gaps, internal
rays, and two disjoint pairs. A separator through a ray in any remaining
drawing carries at least three rays. -/
theorem compatibleDrawingOrders_of_large_uncut_component_induction
    (remaining : ∀ (w : List Junction),
      (∀ u : List Junction, drawingSize u < drawingSize w → CompatibleDrawingOrders u) →
      ∀ (first : Bool) (x : WordPoint w → Nat) (h : RunIndex w → Nat),
      ∀ (order : WordDrawingOrder x h) (injective : Function.Injective h),
      (∀ {s t}, IsStation w s → x s = x t → s = t) →
      ∀ (checked : check (drawWord x h) = true),
      (∀ p : Gap w, 0 < p.val → p.val < w.length → ¬ Nonempty (CeilingCut x p)) →
      (∀ line, DiagramSeparator x line → (raysAt x line).Nonempty → 3 ≤ (raysAt x line).card) →
      ∀ (blocks : Blocks first x),
      (∀ a b : Gap w, blocks.index a = blocks.index b ↔
        topComponent checked (gapSegment order injective a) =
          topComponent checked (gapSegment order injective b)) →
      ∀ i, 4 < (blocks.columns i).card → blocks.HasTwoDisjointPairs i →
        ¬ blocks.InternalTurns i →
        (∀ g ∈ blocks.columns i,
          (∀ p ∈ blocks.columns i, p ≠ g → h (gapRun w p) < h (gapRun w g)) →
          0 < g.val → g.val < w.length → GapCovered x h g) →
        blocks.HasLocalOrderWithOppositeInterfaces h i) :
    ∀ w, CompatibleDrawingOrders w := by
  apply compatibleDrawingOrders_of_remaining_cut_free_induction
  intro w smaller x h order injective stations checked noCut noTwo first
  apply exists_layout_of_large_uncut_component_orders first order injective (fun {_ _} => stations) checked noCut
  intro blocks top i large pairs rays covered
  have many : 1 < w.length := by
    classical
    have card := Finset.card_le_univ (blocks.columns i)
    rw [Fintype.card_fin] at card
    omega
  have three (line : Nat) (separator : DiagramSeparator x line) (someRay : (raysAt x line).Nonempty) :
      3 ≤ (raysAt x line).card := by
    obtain ⟨j, mem⟩ := someRay
    obtain ⟨ray, atLine⟩ := mem_raysAt.mp mem
    have shown : DiagramSeparator x (x (markerPoint j)) := atLine.symm ▸ separator
    have two := shown.two_le_rays_of_no_interior_cut (fun {_ _} => stations) ray many noCut
    rw [atLine] at two
    have notTwo := noTwo line separator
    omega
  exact remaining w smaller first x h order injective (fun {_ _} => stations) checked noCut three
    blocks top i large pairs rays covered

end MapFolding.ComponentAssembly
