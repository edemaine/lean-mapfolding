import MapFolding.ExteriorCapOrders

/-! The size induction handles single-gap cuts and two-ray returns that can be oriented rightward and rising. -/

namespace MapFolding.ComponentAssembly

open GluingCandidate RayDiagram RayDiagram.Segment TunnelInsertion DiagramSeparator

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
    (smaller : ∀ u : List Junction, drawingSize u < drawingSize w → CompatibleDrawingOrders u)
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
      (ih : ∀ u : List Junction, drawingSize u < drawingSize v → CompatibleDrawingOrders u) :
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
private theorem indexed_reverseRuns_geometry {w v : List Junction} {bound : Nat} {mirror : Bool}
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
    (smaller : ∀ u : List Junction, drawingSize u < drawingSize w → CompatibleDrawingOrders u)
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
  have rising : HasRisingRightExcursion xs hs := by
    obtain ⟨pre, middle, post, a, b, split, aCross, bCross, apart, _⟩ := excursion
    have split : runs = pre ++ a :: (middle ++ b :: post) := split
    have aMem : a ∈ runs := split.symm ▸ (by simp : a ∈ pre ++ a :: (middle ++ b :: post))
    have bMem : b ∈ runs := split.symm ▸ (by simp : b ∈ pre ++ a :: (middle ++ b :: post))
    have opposite := (runs_on_sides_of_two_crossings (split ▸ checked) aCross bCross apart).1
    have aDir : a.forward ≠ mirror := ends ▸ heading
    have bDir : (replace b).forward = true := by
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
    exact ⟨atX line, sep, rays, ⟨before, inside, after, replace b, replace a, parts,
      (boundary b bMem).mpr bCross, (boundary a aMem).mpr aCross, disjoint, fresh⟩, bDir, fall⟩
  have size : drawingSize v = drawingSize w := by
    simp [read, drawingSize, reverseWord, List.countP_map, Function.comp_def]
  obtain ⟨layout, nesting⟩ := rising.exists_layout ord inj (drawn.symm ▸ checkedReverse)
    (fun u bound => smaller u (bound.trans_eq size)) false
  have overlaps (g k : Gap w) (overlap : GapOverlap x g k) : GapOverlap xs (e g) (e k) := by
    have gData := bounds g
    have kData := bounds k
    have gLeft := pointBound (gapLeft w g)
    have gRight := pointBound (gapRight w g)
    have kLeft := pointBound (gapLeft w k)
    have kRight := pointBound (gapRight w k)
    cases flag : mirror <;> simp [GapOverlap, reverseX, flag] at gData kData overlap ⊢ <;> omega
  exact exists_layout_of_reversed_nesting read e index levels overlaps layout nesting first

/-- Reversing and normalizing the traversal turns this falling excursion
into a rising rightward one. -/
def HasReversibleFallingExcursion {w : List Junction} (x : WordPoint w → Nat) (h : RunIndex w → Nat) : Prop :=
  ∃ line, DiagramSeparator x line ∧ (raysAt x line).card = 2 ∧
    ∃ excursion : TwoRayExcursion (drawWord x h) line,
      excursion.entering.forward ≠ ((drawWord x h).getLast?.map Run.forward).getD false ∧
      excursion.leaving.height < excursion.entering.height

/-- The residual construction in the size induction concerns only drawings
without an interior single-gap cut, a rising rightward return, or a
falling return that becomes rising and rightward upon reversal. -/
def RemainingCutFreeDrawingOrders (w : List Junction) : Prop :=
  ∀ (x : WordPoint w → Nat) (h : RunIndex w → Nat),
    WordDrawingOrder x h → Function.Injective h →
    (∀ {s t}, IsStation w s → x s = x t → s = t) →
    check (drawWord x h) = true →
    (∀ g : Gap w, 0 < g.val → g.val < w.length → ¬ Nonempty (CeilingCut x g)) →
    ¬ HasRisingRightExcursion x h →
    ¬ HasReversibleFallingExcursion x h →
    ∀ first, ∃ layout : TunnelWallOrder first w.get, RespectsTunnelNesting layout x h

theorem compatibleDrawingOrders_of_remaining_cut_free_induction
    (step : ∀ (w : List Junction),
      (∀ u : List Junction, drawingSize u < drawingSize w → CompatibleDrawingOrders u) →
      RemainingCutFreeDrawingOrders w) :
    ∀ w, CompatibleDrawingOrders w := by
  apply compatibleDrawingOrders_of_cut_free_size_induction
  intro n smaller w fits x h order injective stations checked noCut first
  classical
  have ih (u : List Junction) (less : drawingSize u < drawingSize w) : CompatibleDrawingOrders u :=
    smaller u (less.trans_le fits)
  by_cases excursion : HasRisingRightExcursion x h
  · exact excursion.exists_layout order injective checked ih first
  by_cases falling : HasReversibleFallingExcursion x h
  · obtain ⟨_, separator, two, shape, heading, fall⟩ := falling
    exact exists_layout_of_falling_excursion_by_reversal separator two order checked shape heading fall ih first
  · exact step w ih x h order injective (fun {_ _} => stations) checked noCut excursion falling first

theorem solveAssignment_sound_of_remaining_cut_free_induction
    (step : ∀ (w : List Junction),
      (∀ u : List Junction, drawingSize u < drawingSize w → CompatibleDrawingOrders u) →
      RemainingCutFreeDrawingOrders w) :
    ∀ {n : Nat} (mv : Assignment (n + 1)), solveAssignment mv = true → FlatFoldable mv :=
  solveAssignment_sound_of_compatible_drawing_orders (compatibleDrawingOrders_of_remaining_cut_free_induction step)

end MapFolding.ComponentAssembly
