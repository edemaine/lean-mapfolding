import MapFolding.ThreeRayOrders
import MapFolding.SingleCrossingSlice

/-! Apply the capped side orders to all three-ray separators. -/

namespace MapFolding.DiagramSeparator

open GluingCandidate RayDiagram RayFaceAccounting StackAssembly ComponentAssembly TunnelInsertion

/-- The order on the starting side of a right-going three-ray traversal.
The capped word saves at least three units of the induction size. -/
theorem ThreeRayTraversal.exists_left_side_order {w : List Junction}
    {x : WordPoint w → Nat} {h : RunIndex w → Nat} {line : Nat}
    (traversal : ThreeRayTraversal (drawWord x h) line) (forward : traversal.first.forward = true)
    (order : WordDrawingOrder x h) (injective : Function.Injective h)
    (stations : ∀ {s t}, IsStation w s → x s = x t → s = t)
    (checked : check (drawWord x h) = true) (separator : DiagramSeparator x line)
    (smaller : ∀ u : List Junction, drawingSize u + 3 ≤ drawingSize w → CompatibleDrawingOrders u)
    (first : Bool) :
    Nonempty (SideWallOrder x line h first false) := by
  classical
  let f (t : Nat) := t + 2
  let shift := Run.reindex f id
  let xs := f ∘ x
  let cut := f line
  have left (r : Run) : (shift r).left = f r.left := by
    change min (r.start + 2) (r.finish + 2) = min r.start r.finish + 2
    omega
  have right (r : Run) : (shift r).right = f r.right := by
    change max (r.start + 2) (r.finish + 2) = max r.start r.finish + 2
    omega
  have direction (r : Run) : (shift r).forward = r.forward := by
    simp [shift, Run.reindex, Run.forward, f]
  have ord : WordDrawingOrder xs h :=
    ⟨fun g => Nat.add_lt_add_right (order.gaps g) _, order.east, order.west⟩
  have coord : CoordinateOrder (drawWord x h) f id :=
    ⟨fun {a b} _ _ => by change a + 2 < b + 2 ↔ a < b; omega, fun {_ _} _ _ => Iff.rfl⟩
  have draw : drawWord xs h = (drawWord x h).map shift :=
    drawWord_reindex x h f id
  have valid : check (drawWord xs h) = true := draw ▸ (coord.check_reindex.trans checked)
  have sep : DiagramSeparator xs cut := ⟨ord.gaps, fun g =>
    (separator.separated g).imp (Nat.add_le_add_right · 2) (Nat.add_le_add_right · 2)⟩
  have distinct : ∀ {s t}, IsStation w s → xs s = xs t → s = t :=
    fun isStation equal => stations isStation (Nat.add_right_cancel equal)
  have block (g : Gap w) : rightBlock xs cut g = rightBlock x line g := by
    simp [rightBlock, xs, cut, f]
  obtain ⟨bDir, cDir, leftRuns, rightRuns⟩ := runs_on_sides_of_three_crossings
    (traversal.drawing ▸ checked) traversal.firstCross traversal.secondCross traversal.thirdCross traversal.apart
  let a := shift traversal.first
  let b := shift traversal.second
  let c := shift traversal.third
  let pre := traversal.pre.map shift
  let mid₁ := traversal.firstMiddle.map shift
  let mid₂ := traversal.secondMiddle.map shift
  let post := traversal.post.map shift
  let runs := pre ++ a :: (mid₁ ++ b :: (mid₂ ++ c :: post))
  let top := Finset.univ.sup h
  let bound := Finset.univ.sup xs
  have cuts (r : Run) (cross : r.left < line ∧ line < r.right) :
      (shift r).left < cut ∧ cut < (shift r).right := by
    rw [left, right]
    exact ⟨Nat.add_lt_add_right cross.1 _, Nat.add_lt_add_right cross.2 _⟩
  have drawn : drawWord xs h = runs := by
    rw [draw, traversal.drawing]
    simp only [List.map_append, List.map_cons, runs, pre, a, mid₁, b, mid₂, c, post]
  have sideLeft (r : Run) (mem : r ∈ pre ++ mid₂) : r.right < cut := by
    change r ∈ traversal.pre.map shift ++ traversal.secondMiddle.map shift at mem
    rw [← List.map_append] at mem
    obtain ⟨s, sm, rfl⟩ := List.mem_map.mp mem
    rw [right]
    exact Nat.add_lt_add_right (by simpa only [forward, ite_true] using leftRuns s sm) _
  have sideRight (r : Run) (mem : r ∈ mid₁ ++ post) : cut < r.left := by
    change r ∈ traversal.firstMiddle.map shift ++ traversal.post.map shift at mem
    rw [← List.map_append] at mem
    obtain ⟨s, sm, rfl⟩ := List.mem_map.mp mem
    rw [left]
    exact Nat.add_lt_add_right (by simpa only [forward, ite_true] using rightRuns s sm) _
  have margin (r : Run) (mem : r ∈ runs) : 1 < r.left := by
    rw [← drawn, draw] at mem
    obtain ⟨s, _, rfl⟩ := List.mem_map.mp mem
    rw [left]
    change 1 < s.left + 2
    omega
  have within (r : Run) (mem : r ∈ runs) : r.right ≤ bound := by
    obtain ⟨g, _, _, endAt⟩ := drawWord_run_span_of_gaps ord.gaps (drawn.symm ▸ mem)
    exact endAt.trans_le (Finset.le_sup (Finset.mem_univ _))
  have heights (r : Run) (mem : r ∈ runs) : r.height ≤ top := by
    obtain ⟨g, atHeight, _, _⟩ := drawWord_run_span_of_gaps ord.gaps (drawn.symm ▸ mem)
    exact atHeight.trans_le (Finset.le_sup (Finset.mem_univ _))
  have dirs : a.forward = true ∧ b.forward = false ∧ c.forward = true := by
    simp [a, b, c, direction, forward, bDir, cDir]
  obtain ⟨out⟩ := exists_left_side_order_of_three_crossings ord injective (fun {_ _} => distinct)
    valid drawn sep margin within heights (cuts _ traversal.firstCross) (cuts _ traversal.secondCross)
    (cuts _ traversal.thirdCross) dirs sideLeft sideRight smaller first
  refine ⟨out.transfer id (fun g mem => mem_sideColumns.mpr (block g ▸ mem_sideColumns.mp mem))
    (fun _ _ _ _ eq => eq) ?_ ?_ ?_⟩
  · intro g k _ _ overlap lower
    exact ⟨⟨Nat.add_lt_add_right overlap.1 _, Nat.add_lt_add_right overlap.2 _⟩, lower⟩
  · intro j _
    exact ⟨j, rfl, rfl, rfl, rfl, rfl⟩
  · intro j crosses p _ incident
    exact ⟨j, by simpa only [joinsBlocks, block] using crosses, incident, rfl⟩

end MapFolding.DiagramSeparator

namespace MapFolding.DiagramSeparator

open GluingCandidate StackAssembly TunnelInsertion ComponentAssembly

/-- Pull back an exposed wall order through a reversal of the traversal. -/
theorem SideWallOrder.exists_of_reversed_word
    {w v : List Junction} {x : WordPoint w → Nat} {xs : WordPoint v → Nat}
    {h : RunIndex w → Nat} {hs : RunIndex v → Nat} {line atX : Nat}
    {first side side' : Bool} (read : v = reverseWord w)
    (e : Gap w ≃ Gap v) (index : ∀ g, (e g).val = w.length - g.val)
    (block : ∀ g, rightBlock x line g = side ↔ rightBlock xs atX (e g) = side')
    (overlaps : ∀ g k, GapOverlap x g k → GapOverlap xs (e g) (e k))
    (heights : ∀ g, hs (gapRun v (e g)) = h (gapRun w g))
    (old : SideWallOrder xs atX hs (tunnelPhase first w.get (Fin.last w.length)) side') :
    Nonempty (SideWallOrder x line h first side) := by
  classical
  have length : v.length = w.length := (congrArg List.length read).trans (reverseWord_length w)
  let reverse := reverseIndex (congrArg (· + 1) length)
  have same (g : Gap w) : reverseIndex (congrArg (· + 1) length) g = e g := by
    apply Fin.ext
    rw [index]
    change (reverseIndex (congrArg (· + 1) length) g).val = _
    simp
  have letters (j : Fin w.length) : v.get (reverseIndex length j) = (w.get j).reverseTurn := by
    subst v
    simp only [reverseWord, List.get_eq_getElem, List.getElem_map, List.getElem_reverse]
    have bound := j.isLt
    congr 2
    change w.length - 1 - (reverseIndex length j).val = j.val
    have indexJ := reverseIndex_val length j
    omega
  have maps : (sideColumns x line side).map reverse.toEmbedding = sideColumns xs atX side' := by
    ext p
    obtain ⟨g, rfl⟩ := reverse.surjective p
    rw [Finset.mem_map_equiv, Equiv.symm_apply_apply, mem_sideColumns, mem_sideColumns, same]
    exact block g
  obtain ⟨out, coords, exposed⟩ := PartialWallOrder.exists_of_reversed_read length letters maps old.order
  have atGap (g : Gap w) (mem : g ∈ sideColumns x line side) : e g ∈ sideColumns xs atX side' :=
    mem_sideColumns.mpr ((block g).mp (mem_sideColumns.mp mem))
  have sidesDiffer {d f : Gap w} (diff : rightBlock x line d ≠ rightBlock x line f) :
      rightBlock xs atX (e d) ≠ rightBlock xs atX (e f) := by
    intro eq
    have iff := (block d).trans (eq ▸ (block f).symm)
    generalize dEq : rightBlock x line d = dSide at iff diff
    generalize fEq : rightBlock x line f = fSide at iff diff
    cases side <;> cases dSide <;> cases fSide <;> simp_all
  refine ⟨⟨out, ?_, ?_⟩⟩
  · intro g k gm km overlap heightsLt
    have inside := old.contains (atGap g gm) (atGap k km) (overlaps g k overlap)
      (by rwa [heights g, heights k])
    simpa only [InsideTunnel, coordinateInterval, coords, same] using inside
  · intro j crosses p incident pm wall
    let k := reverseIndex length j
    have before : e j.castSucc = k.succ := (same _).symm.trans (reverseIndex_castSucc length j)
    have after : e j.succ = k.castSucc := (same _).symm.trans (reverseIndex_succ length j)
    have crosses' : joinsBlocks (rightBlock xs atX) k := by
      unfold joinsBlocks at crosses ⊢
      rw [← before, ← after]
      exact (sidesDiffer crosses).symm
    have incident' : e p = k.castSucc ∨ e p = k.succ := by
      rcases incident with rfl | rfl
      · exact Or.inr before
      · exact Or.inl after
    apply exposed j (wall, p)
    simpa only [same] using old.exposed crosses' incident' (atGap p pm) wall

end MapFolding.DiagramSeparator

namespace MapFolding.DiagramSeparator

open GluingCandidate RayDiagram RayFaceAccounting StackAssembly ComponentAssembly TunnelInsertion

/-- A normalized reverse traversal with the corresponding original
columns, cut, and overlap relations. -/
structure ReversedThreeRay {w : List Junction} (x : WordPoint w → Nat) (h : RunIndex w → Nat)
    (line : Nat) (side : Bool) where
  word : List Junction
  xs : WordPoint word → Nat
  hs : RunIndex word → Nat
  cut : Nat
  order : WordDrawingOrder xs hs
  injective : Function.Injective hs
  stations : ∀ {s t}, IsStation word s → xs s = xs t → s = t
  checked : check (drawWord xs hs) = true
  separator : DiagramSeparator xs cut
  traversal : ThreeRayTraversal (drawWord xs hs) cut
  forward : traversal.first.forward = true
  read : word = reverseWord w
  size : drawingSize word = drawingSize w
  gap : Gap w ≃ Gap word
  index : ∀ g, (gap g).val = w.length - g.val
  block : ∀ g, rightBlock x line g = side ↔ rightBlock xs cut (gap g) = false
  overlaps : ∀ g k, GapOverlap x g k → GapOverlap xs (gap g) (gap k)
  heights : ∀ g, hs (gapRun word (gap g)) = h (gapRun w g)
  rayCount : (raysAt xs cut).card = (raysAt x line).card

set_option maxHeartbeats 650000 in
/-- If the final run and the last crossing have the same heading,
normalized reversal brings the terminal side to the left. -/
theorem ThreeRayTraversal.exists_reversal_of_heading {w : List Junction}
    {x : WordPoint w → Nat} {h : RunIndex w → Nat} {line : Nat}
    (traversal : ThreeRayTraversal (drawWord x h) line)
    (heading : traversal.third.forward = (((drawWord x h).getLast?).map Run.forward).getD false)
    (order : WordDrawingOrder x h) (checked : check (drawWord x h) = true)
    (separator : DiagramSeparator x line) :
    Nonempty (ReversedThreeRay x h line traversal.third.forward) := by
  classical
  let runs := drawWord x h
  let valid := RunConditions.of_check checked
  have nonempty : runs ≠ [] := fun empty => by
    rw [show drawWord x h = [] from empty] at checked
    contradiction
  let last := runs.getLast nonempty
  let mirror := last.forward
  have final : runs.dropLast ++ [last] = runs := List.dropLast_append_getLast nonempty
  have ends : (runs.getLast?.map Run.forward).getD false = mirror := by
    rw [List.getLast?_eq_some_getLast nonempty]
    rfl
  have thirdDir : traversal.third.forward = mirror := heading.trans ends
  let bound := max line (max (Finset.univ.sup x) ((abscissas runs).toFinset.sup id))
  let atX := reverseX bound mirror
  let replace := reverseRun bound mirror
  have pointBound (p : WordPoint w) : x p ≤ bound :=
    (Finset.le_sup (Finset.mem_univ p)).trans ((le_max_left _ _).trans (le_max_right _ _))
  have within (r : Run) (mem : r ∈ runs) (p : Nat) (pt : p ∈ r.points) : p ≤ bound :=
    (Finset.le_sup (f := id) (List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨r, mem, pt⟩))).trans
      ((le_max_right _ _).trans (le_max_right _ _))
  have geometry (r : Run) (mem : r ∈ runs) :=
    reverseRun_bounds_and_direction r bound mirror (within r mem r.start (by simp [Run.points]))
      (within r mem r.finish (by simp [Run.points])) (List.all_eq_true.mp valid.ordered r mem)
  have limits (r : Run) (mem : r ∈ runs) : r.left ≤ bound ∧ r.right ≤ bound := by
    have start := within r mem r.start (by simp [Run.points])
    have finish := within r mem r.finish (by simp [Run.points])
    exact ⟨(min_le_left _ _).trans start, max_le start finish⟩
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
  have ⟨e, index, levels, bounds, counts⟩ := indexed_reverseRuns_geometry order ord drawn read pointBound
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
  have split : runs = traversal.pre ++ traversal.first ::
      (traversal.firstMiddle ++ traversal.second :: (traversal.secondMiddle ++ traversal.third :: traversal.post)) :=
    traversal.drawing
  let a := traversal.first
  let b := traversal.second
  let c := traversal.third
  let pre := traversal.pre
  let mid₁ := traversal.firstMiddle
  let mid₂ := traversal.secondMiddle
  let post := traversal.post
  have split : runs = pre ++ a :: (mid₁ ++ b :: (mid₂ ++ c :: post)) := split
  have aMem : a ∈ runs := split.symm ▸ (by simp : a ∈ pre ++ a :: (mid₁ ++ b :: (mid₂ ++ c :: post)))
  have bMem : b ∈ runs := split.symm ▸ (by simp : b ∈ pre ++ a :: (mid₁ ++ b :: (mid₂ ++ c :: post)))
  have cMem : c ∈ runs := split.symm ▸ (by simp : c ∈ pre ++ a :: (mid₁ ++ b :: (mid₂ ++ c :: post)))
  have boundary (r : Run) (mem : r ∈ runs) :
      (replace r).left < atX line ∧ atX line < (replace r).right ↔ r.left < line ∧ line < r.right := by
    obtain ⟨lo, hi⟩ := limits r mem
    have eq := (geometry r mem).1
    change ((replace r).left, (replace r).right) = _ at eq
    cases flag : mirror <;> simp [atX, reverseX, flag] at eq ⊢ <;> omega
  have disjoint (r : Run) (mem : r ∈ runs) :
      (replace r).right < atX line ∨ atX line < (replace r).left ↔ r.right < line ∨ line < r.left := by
    obtain ⟨lo, hi⟩ := limits r mem
    have eq := (geometry r mem).1
    change ((replace r).left, (replace r).right) = _ at eq
    cases flag : mirror <;> simp [atX, reverseX, flag] at eq ⊢ <;> omega
  have parts : drawWord xs hs =
      post.reverse.map replace ++ replace c :: (mid₂.reverse.map replace ++ replace b ::
        (mid₁.reverse.map replace ++ replace a :: pre.reverse.map replace)) := by
    rw [drawn]
    change reverseRuns runs bound mirror = _
    rw [split]
    simp [reverseRuns, replace, List.reverse_append, List.reverse_cons, List.map_append, List.append_assoc]
  let shape : ThreeRayTraversal (drawWord xs hs) (atX line) :=
    ⟨post.reverse.map replace, mid₂.reverse.map replace, mid₁.reverse.map replace, pre.reverse.map replace,
      replace c, replace b, replace a, parts, (boundary c cMem).mpr traversal.thirdCross,
      (boundary b bMem).mpr traversal.secondCross, (boundary a aMem).mpr traversal.firstCross, by
        intro s member
        rw [← List.map_append, ← List.map_append, ← List.map_append] at member
        obtain ⟨r, orig, rfl⟩ := List.mem_map.mp member
        have apart : r ∈ pre ++ mid₁ ++ mid₂ ++ post := by
          simpa only [List.mem_append, List.mem_reverse, or_comm, or_left_comm, or_assoc] using orig
        have mem : r ∈ runs := by
          rw [split]
          simp only [List.mem_append, List.mem_cons] at apart ⊢
          tauto
        exact (disjoint r mem).mpr (traversal.apart r apart)⟩
  have forward : shape.first.forward = true := by
    change (reverseRun bound mirror c).forward = true
    rw [(geometry c cMem).2, show c.forward = mirror from thirdDir]
    cases mirror <;> rfl
  have size : drawingSize v = drawingSize w := by
    simp [read, drawingSize, reverseWord, List.countP_map, Function.comp_def]
  have overlaps (g k : Gap w) (overlap : GapOverlap x g k) : GapOverlap xs (e g) (e k) := by
    have gData := bounds g
    have kData := bounds k
    have gLeft := pointBound (gapLeft w g)
    have gRight := pointBound (gapRight w g)
    have kLeft := pointBound (gapLeft w k)
    have kRight := pointBound (gapRight w k)
    cases flag : mirror <;> simp [GapOverlap, reverseX, flag] at gData kData overlap ⊢ <;> omega
  have side (g : Gap w) : rightBlock x line g = traversal.third.forward ↔ rightBlock xs (atX line) (e g) = false := by
    have here := bounds g
    have original := separator.separated g
    have width := order.gaps g
    have left := pointBound (gapLeft w g)
    have right := pointBound (gapRight w g)
    have cut : line ≤ bound := le_max_left _ _
    rw [thirdDir]
    cases flag : mirror <;> simp [rightBlock, atX, reverseX, flag] at here ⊢ <;> omega
  exact ⟨⟨v, xs, hs, atX line, ord, inj, fun {_ _} => stations, drawn.symm ▸ checkedReverse, sep, shape, forward,
    read, size, e, index, side, overlaps, levels, counts line (le_max_left _ _)⟩⟩

/-- Recover the terminal-side order from a normalized reverse traversal. -/
theorem ThreeRayTraversal.exists_terminal_side_order_of_heading {w : List Junction}
    {x : WordPoint w → Nat} {h : RunIndex w → Nat} {line : Nat}
    (traversal : ThreeRayTraversal (drawWord x h) line)
    (heading : traversal.third.forward = (((drawWord x h).getLast?).map Run.forward).getD false)
    (order : WordDrawingOrder x h) (checked : check (drawWord x h) = true)
    (separator : DiagramSeparator x line)
    (smaller : ∀ u : List Junction, drawingSize u + 3 ≤ drawingSize w → CompatibleDrawingOrders u)
    (first : Bool) :
    Nonempty (SideWallOrder x line h first traversal.third.forward) := by
  obtain ⟨rev⟩ := traversal.exists_reversal_of_heading heading order checked separator
  obtain ⟨out⟩ := rev.traversal.exists_left_side_order rev.forward rev.order rev.injective (fun {_ _} => rev.stations)
    rev.checked rev.separator (fun u bound => smaller u (bound.trans_eq rev.size))
    (tunnelPhase first w.get (Fin.last w.length))
  exact SideWallOrder.exists_of_reversed_word rev.read rev.gap rev.index rev.block rev.overlaps rev.heights out

end MapFolding.DiagramSeparator

namespace MapFolding.DiagramSeparator

open GluingCandidate StackAssembly ComponentAssembly TunnelInsertion

/-- An exposed side order of a padded drawing restricts to the
corresponding side of its unchanged prefix. -/
def SideWallOrder.of_scaled_prefix {w v : List Junction}
    {x : WordPoint w → Nat} {h : RunIndex w → Nat} {line : Nat}
    {xs : WordPoint v → Nat} {hs : RunIndex v → Nat} {first side : Bool}
    (interval : JunctionInterval v.length w.length)
    (starts : interval.start = 0) (letters : interval.letters v.get = w.get)
    (heights : ∀ g, hs (gapRun v (interval.gap g)) = 2 * h (gapRun w g) + 1)
    (bounds : ∀ g, xs (gapLeft v (interval.gap g)) = 3 * x (gapLeft w g) ∧
      xs (gapRight v (interval.gap g)) = 3 * x (gapRight w g))
    (out : SideWallOrder xs (3 * line) hs first side) :
    SideWallOrder x line h first side := by
  have block (g : Gap w) : rightBlock xs (3 * line) (interval.gap g) = rightBlock x line g := by
    simp only [rightBlock, (bounds g).1]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    omega
  have startGap : interval.gap 0 = 0 := Fin.ext (by change interval.start + 0 = 0; simp [starts])
  have junctionParity (j : Fin w.length) : j.val % 2 = (interval.junction j).val % 2 := by
    change j.val % 2 = (interval.start + j.val) % 2
    simp [starts]
  refine out.transfer interval.gap (fun g mem => mem_sideColumns.mpr (block g ▸ mem_sideColumns.mp mem))
    (fun _ _ _ _ eq => interval.gapEmbedding.injective eq) ?_ ?_ ?_
  · intro g k _ _ overlaps lower
    have ⟨left, right⟩ := overlaps
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [(bounds g).1, (bounds k).2]
      omega
    · rw [(bounds k).1, (bounds g).2]
      omega
    · rw [heights g, heights k]
      omega
  · intro j _
    have phase := interval.phase_at first v.get j.castSucc
    rw [startGap, tunnelPhase_zero, letters, interval.gap_castSucc] at phase
    exact ⟨interval.junction j, interval.gap_castSucc j, interval.gap_succ j,
      (congrFun letters j).symm, junctionParity j, phase⟩
  · intro j crosses p _ incident
    have cross : joinsBlocks (rightBlock xs (3 * line)) (interval.junction j) := by
      unfold joinsBlocks at crosses ⊢
      rwa [← interval.gap_castSucc, ← interval.gap_succ, block, block]
    refine ⟨interval.junction j, cross, ?_, junctionParity j⟩
    rcases incident with rfl | rfl
    · exact Or.inl (interval.gap_castSucc j)
    · exact Or.inr (interval.gap_succ j)

end MapFolding.DiagramSeparator

namespace MapFolding.DiagramSeparator

open GluingCandidate RayDiagram RayFaceAccounting StackAssembly ComponentAssembly TunnelInsertion

/-- Padding a three-ray traversal by one west turn retains the
original prefix and all three crossings, and reverses the final heading. -/
structure PaddedThreeRay {w : List Junction} (x : WordPoint w → Nat) (h : RunIndex w → Nat)
    (line : Nat) (side : Bool) where
  word : List Junction
  xs : WordPoint word → Nat
  hs : RunIndex word → Nat
  order : WordDrawingOrder xs hs
  injective : Function.Injective hs
  stations : ∀ {s t}, IsStation word s → xs s = xs t → s = t
  checked : check (drawWord xs hs) = true
  separator : DiagramSeparator xs (3 * line)
  traversal : ThreeRayTraversal (drawWord xs hs) (3 * line)
  thirdHeading : traversal.third.forward = side
  lastHeading : traversal.third.forward = (((drawWord xs hs).getLast?).map Run.forward).getD false
  size : drawingSize word = drawingSize w + 1
  interval : JunctionInterval word.length w.length
  start : interval.start = 0
  letters : interval.letters word.get = w.get
  heights : ∀ g, hs (gapRun word (interval.gap g)) = 2 * h (gapRun w g) + 1
  bounds : ∀ g, xs (gapLeft word (interval.gap g)) = 3 * x (gapLeft w g) ∧
    xs (gapRight word (interval.gap g)) = 3 * x (gapRight w g)
  rayCount : (raysAt xs (3 * line)).card = (raysAt x line).card

set_option maxHeartbeats 650000 in
/-- A terminal west turn can correct the heading for normalization.
Its extra junction is paid for by the rays deleted by the caps. -/
theorem ThreeRayTraversal.exists_padding_of_heading {w : List Junction}
    {x : WordPoint w → Nat} {h : RunIndex w → Nat} {line : Nat}
    (traversal : ThreeRayTraversal (drawWord x h) line)
    (oppositeHeading : traversal.third.forward ≠ (((drawWord x h).getLast?).map Run.forward).getD false)
    (order : WordDrawingOrder x h)
    (stations : ∀ {s t}, IsStation w s → x s = x t → s = t)
    (checked : check (drawWord x h) = true) (separator : DiagramSeparator x line)
    (rayPresent : (raysAt x line).Nonempty) :
    Nonempty (PaddedThreeRay x h line traversal.third.forward) := by
  classical
  let runs := drawWord x h
  have nonempty : runs ≠ [] := fun empty => by
    rw [show drawWord x h = [] from empty] at checked
    contradiction
  let last := runs.getLast nonempty
  have final : runs.dropLast ++ [last] = runs := List.dropLast_append_getLast nonempty
  have ends : (runs.getLast?.map Run.forward).getD false = last.forward := by
    rw [List.getLast?_eq_some_getLast nonempty]
    rfl
  have heading : traversal.third.forward ≠ last.forward := fun equal => oppositeHeading (equal.trans ends.symm)
  let cap := shortWestRun last
  let padded := runs.map spaceForTurn ++ [cap]
  let v := word padded
  have checkedPadded : check padded = true ∧ v = w ++ [.west] := by
    have original : check (runs.dropLast ++ [last]) = true := final.symm ▸ checked
    have extra := check_append_short_west original
    have eq : runs.dropLast ++ [last] = drawWord x h := final
    simpa [eq, padded, v, cap, spaceForTurn, shortWestRun, word_drawWord_of_order order] using extra
  obtain ⟨valid, read⟩ := checkedPadded
  obtain ⟨xs, hs, ord, inj, fresh, drawn⟩ := exists_indexed_drawing_of_check valid
  obtain ⟨interval, start, letters, levels, bounds, capBounds, counts⟩ :=
    indexed_shortWest_geometry order ord last drawn read
  have capApart : cap.right < 3 * line ∨ 3 * line < cap.left := by
    apply shortWestRun_apart
    intro eq
    have avoids := separator_avoids_stations_at_ray (h := h) (fun {_ _} => stations) rayPresent
    apply avoids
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
  let a := traversal.first
  let b := traversal.second
  let c := traversal.third
  let before := traversal.pre.map spaceForTurn
  let mid₁ := traversal.firstMiddle.map spaceForTurn
  let mid₂ := traversal.secondMiddle.map spaceForTurn
  let after := traversal.post.map spaceForTurn ++ [cap]
  have parts : drawWord xs hs = before ++ spaceForTurn a :: (mid₁ ++ spaceForTurn b :: (mid₂ ++ spaceForTurn c :: after)) := by
    rw [drawn]
    change runs.map spaceForTurn ++ [cap] = _
    rw [show runs = traversal.pre ++ a :: (traversal.firstMiddle ++ b :: (traversal.secondMiddle ++ c :: traversal.post))
      from traversal.drawing]
    simp [before, mid₁, mid₂, after, List.map_append, List.append_assoc]
  have boundary (r : Run) (cross : r.left < line ∧ line < r.right) :
      (spaceForTurn r).left < 3 * line ∧ 3 * line < (spaceForTurn r).right := by
    rw [(spaceForTurn_bounds r).1, (spaceForTurn_bounds r).2.1]
    omega
  have disjoint (r : Run) (mem : r ∈ before ++ mid₁ ++ mid₂ ++ after) :
      r.right < 3 * line ∨ 3 * line < r.left := by
    have eq : before ++ mid₁ ++ mid₂ ++ after =
        (traversal.pre ++ traversal.firstMiddle ++ traversal.secondMiddle ++ traversal.post).map spaceForTurn ++ [cap] := by
      simp [before, mid₁, mid₂, after, List.map_append, List.append_assoc]
    rw [eq, List.mem_append] at mem
    rcases mem with earlier | tip
    · obtain ⟨s, source, rfl⟩ := List.mem_map.mp earlier
      rw [(spaceForTurn_bounds s).1, (spaceForTurn_bounds s).2.1]
      exact (traversal.apart s source).imp (fun lt => by omega) (fun lt => by omega)
    · obtain rfl := List.mem_singleton.mp tip
      exact capApart
  let shape : ThreeRayTraversal (drawWord xs hs) (3 * line) :=
    ⟨before, mid₁, mid₂, after, spaceForTurn a, spaceForTurn b, spaceForTurn c, parts,
      boundary a traversal.firstCross, boundary b traversal.secondCross, boundary c traversal.thirdCross, disjoint⟩
  have same : shape.third.forward = traversal.third.forward := (spaceForTurn_bounds c).2.2
  have endsAgree : shape.third.forward = (((drawWord xs hs).getLast?).map Run.forward).getD false := by
    rw [same, drawn]
    change traversal.third.forward = ((runs.map spaceForTurn ++ [cap]).getLast?.map Run.forward).getD false
    simp [cap, shortWestRun_forward]
    cases d : traversal.third.forward <;> cases e : last.forward <;> simp_all
  have size : drawingSize v = drawingSize w + 1 := by
    simp [read, drawingSize, Junction.switchWalls, Nat.add_right_comm]
  exact ⟨⟨v, xs, hs, ord, inj, fun {_ _} => fresh, drawn.symm ▸ valid, sep, shape, same, endsAgree, size,
    interval, start, letters, levels, bounds, counts line⟩⟩

/-- Recover the terminal-side order, adding a west turn only when
the last run and the last crossing have opposite headings. -/
theorem ThreeRayTraversal.exists_terminal_side_order {w : List Junction}
    {x : WordPoint w → Nat} {h : RunIndex w → Nat} {line : Nat}
    (traversal : ThreeRayTraversal (drawWord x h) line)
    (order : WordDrawingOrder x h)
    (stations : ∀ {s t}, IsStation w s → x s = x t → s = t)
    (checked : check (drawWord x h) = true) (separator : DiagramSeparator x line)
    (rayPresent : (raysAt x line).Nonempty)
    (smaller : ∀ u : List Junction, drawingSize u + 2 ≤ drawingSize w → CompatibleDrawingOrders u)
    (first : Bool) :
    Nonempty (SideWallOrder x line h first traversal.third.forward) := by
  by_cases heading : traversal.third.forward = (((drawWord x h).getLast?).map Run.forward).getD false
  · exact traversal.exists_terminal_side_order_of_heading heading order checked separator
      (fun u le => smaller u (by omega)) first
  obtain ⟨padded⟩ := traversal.exists_padding_of_heading heading order (fun {_ _} => stations) checked separator rayPresent
  obtain ⟨out⟩ := padded.traversal.exists_terminal_side_order_of_heading padded.lastHeading padded.order padded.checked
    padded.separator (fun u le => smaller u (by have size := padded.size; omega)) first
  exact ⟨(padded.thirdHeading ▸ out).of_scaled_prefix padded.interval padded.start padded.letters padded.heights padded.bounds⟩

/-- A three-ray separator with a right-going first crossing splits
the size induction into compatible exposed wall orders. -/
theorem exists_layout_of_rightward_three_ray_separator {w : List Junction}
    {x : WordPoint w → Nat} {h : RunIndex w → Nat} {line : Nat}
    (separator : DiagramSeparator x line) (three : (raysAt x line).card = 3)
    (traversal : ThreeRayTraversal (drawWord x h) line) (forward : traversal.first.forward = true)
    (order : WordDrawingOrder x h) (injective : Function.Injective h)
    (stations : ∀ {s t}, IsStation w s → x s = x t → s = t)
    (checked : check (drawWord x h) = true)
    (smaller : ∀ u : List Junction, drawingSize u + 2 ≤ drawingSize w → CompatibleDrawingOrders u)
    (first : Bool) :
    ∃ layout : TunnelWallOrder first w.get, RespectsTunnelNesting layout x h := by
  have matched := (geometryValid_of_check checked).2
  have sameSide := alignedRaysSameSide order injective (fun {_ _} => stations) checked
  obtain ⟨chosen, direction⟩ := separator.exists_joining_direction order injective matched sameSide
  obtain ⟨left⟩ := traversal.exists_left_side_order forward order injective (fun {_ _} => stations) checked separator
    (fun u le => smaller u (by omega)) chosen
  have last : traversal.third.forward = true :=
    (runs_on_sides_of_three_crossings (traversal.drawing ▸ checked) traversal.firstCross traversal.secondCross
      traversal.thirdCross traversal.apart).2.1.trans forward
  have rays : (raysAt x line).Nonempty := Finset.card_pos.mp (by rw [three]; decide)
  obtain ⟨right⟩ := traversal.exists_terminal_side_order order (fun {_ _} => stations) checked separator rays
    (fun u le => smaller u (by omega)) chosen
  obtain ⟨layout, nesting, _⟩ := separator.exists_joined_layout_of_side_wall_orders injective (fun side => by
    cases side
    · exact left
    · exact last ▸ right) direction
  by_cases same : first = chosen
  · exact same.symm ▸ ⟨layout, nesting⟩
  · have flip : first = !chosen := by cases first <;> cases chosen <;> simp_all
    exact flip.symm ▸ ⟨layout.flip, fun g k lower overlap =>
      (layout.inside_flip_iff g k).mpr (nesting g k lower overlap)⟩

end MapFolding.DiagramSeparator

namespace MapFolding.DiagramSeparator

open GluingCandidate RayDiagram RayFaceAccounting StackAssembly ComponentAssembly TunnelInsertion

/-- Every three-ray separator can be assembled inside the size induction. -/
theorem exists_layout_of_three_ray_separator {w : List Junction}
    {x : WordPoint w → Nat} {h : RunIndex w → Nat} {line : Nat}
    (separator : DiagramSeparator x line) (three : (raysAt x line).card = 3)
    (order : WordDrawingOrder x h) (injective : Function.Injective h)
    (stations : ∀ {s t}, IsStation w s → x s = x t → s = t)
    (checked : check (drawWord x h) = true)
    (smaller : ∀ u : List Junction, drawingSize u < drawingSize w → CompatibleDrawingOrders u)
    (first : Bool) :
    ∃ layout : TunnelWallOrder first w.get, RespectsTunnelNesting layout x h := by
  obtain ⟨traversal⟩ := separator.exists_threeRayTraversal three order injective (fun {_ _} => stations) checked
  by_cases forward : traversal.first.forward = true
  · exact exists_layout_of_rightward_three_ray_separator separator three traversal forward order injective
      (fun {_ _} => stations) checked (fun u le => smaller u (by omega)) first
  have solve {v : List Junction} {xs : WordPoint v → Nat} {hs : RunIndex v → Nat} {cut : Nat} {side : Bool}
      (rev : ReversedThreeRay xs hs cut side) (count : (raysAt xs cut).card = 3)
      (ih : ∀ u, drawingSize u + 2 ≤ drawingSize v → CompatibleDrawingOrders u) (phase : Bool) :
      ∃ layout : TunnelWallOrder phase v.get, RespectsTunnelNesting layout xs hs := by
    obtain ⟨layout, nests⟩ := exists_layout_of_rightward_three_ray_separator rev.separator
      (rev.rayCount.trans count) rev.traversal rev.forward rev.order rev.injective
      (fun {_ _} => rev.stations) rev.checked (fun u le => ih u (le.trans_eq rev.size)) false
    exact exists_layout_of_reversed_nesting rev.read rev.gap rev.index rev.heights rev.overlaps layout nests phase
  by_cases heading : traversal.third.forward = (((drawWord x h).getLast?).map Run.forward).getD false
  · obtain ⟨rev⟩ := traversal.exists_reversal_of_heading heading order checked separator
    exact solve rev three (fun u le => smaller u (by omega)) first
  have rays : (raysAt x line).Nonempty := Finset.card_pos.mp (by rw [three]; decide)
  obtain ⟨pad⟩ := traversal.exists_padding_of_heading heading order (fun {_ _} => stations) checked separator rays
  obtain ⟨rev⟩ := pad.traversal.exists_reversal_of_heading pad.lastHeading pad.order pad.checked pad.separator
  obtain ⟨layout, nests⟩ := solve rev (pad.rayCount.trans three)
    (fun u le => smaller u (by have size := pad.size; omega)) first
  exact exists_layout_of_compatible_prefix pad.interval pad.start pad.letters pad.heights pad.bounds layout nests

end MapFolding.DiagramSeparator

namespace MapFolding.ComponentAssembly

open GluingCandidate RayDiagram RayDiagram.Segment RayFaceAccounting StackAssembly DiagramSeparator

/-- After solving three-ray separators, only the cut-free drawings
with no two- or three-ray separator remain in the induction. -/
def RemainingThreeRayCutFreeDrawingOrders (w : List Junction) : Prop :=
  ∀ (x : WordPoint w → Nat) (h : RunIndex w → Nat),
    WordDrawingOrder x h → Function.Injective h →
    (∀ {s t}, IsStation w s → x s = x t → s = t) →
    check (drawWord x h) = true →
    (∀ g : Gap w, 0 < g.val → g.val < w.length → ¬ Nonempty (CeilingCut x g)) →
    (∀ line, DiagramSeparator x line → (raysAt x line).card ≠ 2) →
    (∀ line, DiagramSeparator x line → (raysAt x line).card ≠ 3) →
    ∀ first, ∃ layout : TunnelWallOrder first w.get, RespectsTunnelNesting layout x h

theorem compatibleDrawingOrders_of_refined_remaining_three_ray_cut_free_induction
    (step : ∀ (w : List Junction),
      (∀ u : List Junction, drawingInductionSize u < drawingInductionSize w → CompatibleDrawingOrders u) →
      RemainingThreeRayCutFreeDrawingOrders w) :
    ∀ w, CompatibleDrawingOrders w := by
  apply compatibleDrawingOrders_of_refined_remaining_cut_free_induction
  intro w smaller x h order injective stations checked noCut noTwo first
  by_cases hasThree : ∃ line, DiagramSeparator x line ∧ (raysAt x line).card = 3
  · obtain ⟨_, separator, three⟩ := hasThree
    exact exists_layout_of_three_ray_separator separator three order injective
      (fun {_ _} => stations) checked (fun u lt => smaller u (drawingInductionSize_lt_of_drawingSize_lt lt)) first
  · exact step w smaller x h order injective (fun {_ _} => stations) checked noCut noTwo
      (fun line cut rays => hasThree ⟨line, cut, rays⟩) first

theorem compatibleDrawingOrders_of_remaining_three_ray_cut_free_induction
    (step : ∀ (w : List Junction),
      (∀ u : List Junction, drawingSize u < drawingSize w → CompatibleDrawingOrders u) →
      RemainingThreeRayCutFreeDrawingOrders w) :
    ∀ w, CompatibleDrawingOrders w :=
  compatibleDrawingOrders_of_refined_remaining_three_ray_cut_free_induction
    (fun w prior => step w (fun u lt => prior u (drawingInductionSize_lt_of_drawingSize_lt lt)))

theorem solveAssignment_sound_of_remaining_three_ray_cut_free_induction
    (step : ∀ (w : List Junction),
      (∀ u : List Junction, drawingSize u < drawingSize w → CompatibleDrawingOrders u) →
      RemainingThreeRayCutFreeDrawingOrders w) :
    ∀ {n : Nat} (mv : Assignment (n + 1)), solveAssignment mv = true → FlatFoldable mv :=
  solveAssignment_sound_of_compatible_drawing_orders
    (compatibleDrawingOrders_of_remaining_three_ray_cut_free_induction step)

/-- The residual component has at least five columns, internal rays,
and two disjoint pairs. Every ray separator has at least four crossings. -/
theorem compatibleDrawingOrders_of_large_component_without_small_separators
    (remaining : ∀ (w : List Junction),
      (∀ u : List Junction, drawingSize u < drawingSize w → CompatibleDrawingOrders u) →
      ∀ (first : Bool) (x : WordPoint w → Nat) (h : RunIndex w → Nat),
      ∀ (order : WordDrawingOrder x h) (injective : Function.Injective h),
      (∀ {s t}, IsStation w s → x s = x t → s = t) →
      ∀ (checked : check (drawWord x h) = true),
      (∀ p : Gap w, 0 < p.val → p.val < w.length → ¬ Nonempty (CeilingCut x p)) →
      (∀ line, DiagramSeparator x line → (raysAt x line).Nonempty → 4 ≤ (raysAt x line).card) →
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
  apply compatibleDrawingOrders_of_remaining_three_ray_cut_free_induction
  intro w smaller x h order injective stations checked noCut noTwo noThree first
  apply exists_layout_of_large_uncut_component_orders first order injective (fun {_ _} => stations) checked noCut
  intro blocks top i large pairs rays covered
  have many : 1 < w.length := by
    classical
    have card := Finset.card_le_univ (blocks.columns i)
    rw [Fintype.card_fin] at card
    omega
  have four (line : Nat) (separator : DiagramSeparator x line) (someRay : (raysAt x line).Nonempty) :
      4 ≤ (raysAt x line).card := by
    obtain ⟨j, mem⟩ := someRay
    obtain ⟨ray, atLine⟩ := mem_raysAt.mp mem
    have shown : DiagramSeparator x (x (markerPoint j)) := atLine.symm ▸ separator
    have two := shown.two_le_rays_of_no_interior_cut (fun {_ _} => stations) ray many noCut
    rw [atLine] at two
    have notTwo := noTwo line separator
    have notThree := noThree line separator
    omega
  exact remaining w smaller first x h order injective (fun {_ _} => stations) checked noCut four
    blocks top i large pairs rays covered

end MapFolding.ComponentAssembly
