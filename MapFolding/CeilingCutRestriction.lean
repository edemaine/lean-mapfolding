import MapFolding.DiagramCutAssembly
import MapFolding.CeilingCutChains
import MapFolding.DiagramSeparation
import MapFolding.SingleCrossingSlice
import MapFolding.OrientationComponents

/-! Clipping at an isolated interior point of a ceiling preserves the
horizontal run checks. The two neighboring units of the cut guarantee
that both pieces of the shortened ceiling remain uncovered. -/

namespace MapFolding.ComponentAssembly

open GluingCandidate RayDiagram RayFaceAccounting StackAssembly

variable {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
variable {g : Gap word}

/-- Removing later runs leaves the traversal indices of the retained
segments unchanged. -/
theorem _root_.MapFolding.RayDiagram.Segment.ofColumn_ofPrefix {pre post : List Run}
    (checked : check pre = true) (whole : check (pre ++ post) = true)
    (i : Fin ((RayDiagram.word pre).length + 1))
    (k : Fin ((RayDiagram.word (pre ++ post)).length + 1)) (index : i.val = k.val) :
    (Segment.ofColumn checked i).ofPrefix = Segment.ofColumn whole k := by
  have nonempty {runs : List Run} (h : check runs = true) : runs ≠ [] := by
    intro eq
    subst runs
    contradiction
  have lengthI : i.val < (Segment.all pre).length := by
    rw [Segment.all_length (nonempty checked)]
    exact i.isLt
  have lengthK : k.val < (Segment.all (pre ++ post)).length := by
    rw [Segment.all_length (nonempty whole)]
    exact k.isLt
  let data {runs : List Run} (s : Segment runs) := (s.run.height, s.traversalEndpoints)
  let flatData (runs : List Run) :=
    runs.flatMap (fun r => (r.points.zip r.points.tail).map (r.height, ·))
  have ends : flatData (pre ++ post) = flatData pre ++ flatData post := List.flatMap_append
  have read : (Segment.all (pre ++ post)).map data =
      (Segment.all pre).map data ++ flatData post := by
    rw [Segment.all_traversalData]
    change flatData (pre ++ post) = _
    have preData : (Segment.all pre).map data = flatData pre := Segment.all_traversalData pre
    rw [ends, preData]
  have atI : i.val < ((Segment.all pre).map data).length := by simpa using lengthI
  have first : data (Segment.ofColumn checked i) = data (Segment.ofColumn whole k) := by
    have atIndex := congrArg (fun xs : List (Nat × Nat × Nat) => xs[k.val]?) read
    have lhs : ((Segment.all (pre ++ post)).map data)[k.val]? = some (data (Segment.ofColumn whole k)) := by
      rw [List.getElem?_map, List.getElem?_eq_getElem lengthK]
      rfl
    have rhs : ((Segment.all pre).map data ++ flatData post)[k.val]? = some (data (Segment.ofColumn checked i)) := by
      rw [← index, List.getElem?_append_left atI, List.getElem?_map, List.getElem?_eq_getElem lengthI]
      rfl
    exact (Option.some.inj (lhs.symm.trans (atIndex.trans rhs))).symm
  exact Segment.eq_of_traversalData (RunConditions.of_check whole)
    (congrArg Prod.fst first) (congrArg Prod.snd first)

/-- A column on a surviving run of a prefix has an index in the
word of that prefix. -/
theorem _root_.MapFolding.RayDiagram.Segment.column_index_le_of_run_mem_prefix
    {pre post : List Run} (checked : check pre = true) (whole : check (pre ++ post) = true)
    (length : (RayDiagram.word pre).length ≤ (RayDiagram.word (pre ++ post)).length)
    (q : Fin ((RayDiagram.word (pre ++ post)).length + 1))
    (kept : (Segment.ofColumn whole q).run ∈ pre) : q.val ≤ (RayDiagram.word pre).length := by
  let s := (Segment.ofColumn whole q).toPrefix kept
  obtain ⟨j, atJ⟩ := List.mem_iff_get.mp (Segment.mem_all s)
  have nonempty : pre ≠ [] := List.ne_nil_of_mem kept
  let i : Fin ((RayDiagram.word pre).length + 1) := j.cast (Segment.all_length nonempty)
  have prefixS : Segment.ofColumn checked i = s := by
    unfold Segment.ofColumn
    change (Segment.all pre).get (Fin.cast _ (j.cast _)) = s
    simpa only [List.get_eq_getElem, Fin.val_cast] using atJ
  let k := i.castLE (Nat.add_le_add_right length 1)
  have lifting := Segment.ofColumn_ofPrefix checked whole i k rfl
  rw [prefixS, Segment.ofPrefix_toPrefix] at lifting
  have same := Segment.ofColumn_injective whole lifting
  have index := congrArg Fin.val same
  change q.val = i.val at index
  exact index.symm ▸ Nat.le_of_lt_succ i.isLt


/-- Removing an unmarked maximal terminal run produces a checked
drawing for the word with its final turn removed. -/
theorem _root_.MapFolding.RayDiagram.check_dropLast_of_top_terminal_run
    {pre : List Run} {r : Run} (whole : check (pre ++ [r]) = true)
    (nonempty : pre ≠ []) (unmarked : r.marks = [])
    (maximal : ∀ s : Segment (pre ++ [r]), s.run = r → s.IsTop) :
    check pre = true ∧ RayDiagram.word pre = (RayDiagram.word (pre ++ [r])).dropLast := by
  refine ⟨check_prefix_of_top_terminal_run whole nonempty unmarked maximal, ?_⟩
  have ends := (List.dropLast_append_getLast nonempty).symm
  conv => rhs; rw [ends]
  rw [word_snoc_unmarked pre.dropLast (pre.getLast nonempty) r unmarked, ← ends]
  simp

/-- A maximal terminal unmarked run may be removed from a witnessed
word without affecting the acceptance of the resulting prefix. -/
theorem _root_.MapFolding.GluingCandidate.solveWordCached_dropLast_of_top_terminal_run
    {pre : List Run} {r : Run} (whole : check (pre ++ [r]) = true)
    (nonempty : pre ≠ []) (unmarked : r.marks = [])
    (maximal : ∀ s : Segment (pre ++ [r]), s.run = r → s.IsTop) :
    solveWordCached (RayDiagram.word (pre ++ [r])).dropLast = true := by
  obtain ⟨checked, read⟩ := check_dropLast_of_top_terminal_run whole nonempty unmarked maximal
  exact (AcceptedGap.solveWordCached_iff_diagram _).mpr ⟨pre, read, checked⟩

/-- Consecutive units crossed only by the ceiling permit slicing along
their common boundary. All other gaps keep their balance tests. -/
theorem CeilingCut.run_conditions_at_internal_line (before after : CeilingCut x g)
    (adjacent : before.left + 1 = after.left)
    (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (checked : check (drawWord x height) = true)
    {lo hi : Nat} (within : ∀ p, lo ≤ x p ∧ x p ≤ hi) :
    RunConditions (slice (drawWord x height) lo after.left) ∧
      RunConditions (slice (drawWord x height) after.left hi) := by
  let runs := drawWord x height
  have lowerBound : lo < after.left := by
    have inside := before.inside.1
    have bound := (within (gapLeft word g)).1
    omega
  have upperBound : after.left < hi := after.inside.2.trans_le (within _).2
  have separated : IsSeparator runs lo ∧ IsSeparator runs hi := by
    have bounds (r : Run) (rm : r ∈ runs) (a b : Nat) (seg : (a, b) ∈ r.segments) : lo ≤ a ∧ b ≤ hi := by
      obtain ⟨p, _, left, right⟩ := DiagramSeparator.gap_of_segment order injective rm seg
      exact ⟨left.symm ▸ (within _).1, right.symm ▸ (within _).2⟩
    exact ⟨fun r rm a b seg h => h.1.not_ge (bounds r rm a b seg).1,
      fun r rm a b seg h => h.2.not_ge (bounds r rm a b seg).2⟩
  apply (RunConditions.of_check checked).slice_at_isolated_cut
    lowerBound upperBound separated.1 separated.2
  intro r rm a b seg left right low lm lower
  obtain ⟨p, ph, pl, pr⟩ := DiagramSeparator.gap_of_segment order injective rm seg
  have eq : p = g := by
    by_contra ne
    rw [pl] at left
    rw [pr] at right
    exact (after.excludes p ne).elim right.not_ge (fun h => left.not_ge h.le)
  have clear (cut : CeilingCut x g) (covers : low.left ≤ cut.left ∧ cut.left < low.right) : False := by
    obtain ⟨l, h, segment, hl, hh⟩ := low.segment_covering_unit covers.1 covers.2
    obtain ⟨q, qh, ql, qr⟩ := DiagramSeparator.gap_of_segment order injective lm segment
    have ne : q ≠ g := fun same => lower.ne (qh.trans (same ▸ eq.symm ▸ ph).symm)
    rw [ql] at hl
    rw [qr] at hh
    exact (cut.excludes q ne).elim hh.not_ge hl.not_gt
  have unit : after.left - 1 = before.left := by omega
  exact ⟨fun covers => clear before (unit ▸ covers), clear after⟩

theorem doubled_drawing_order (order : WordDrawingOrder x height) :
    WordDrawingOrder (fun p => 2 * x p) height := by
  refine ⟨fun p => ?_, order.east, order.west⟩
  have step := order.gaps p
  omega

theorem doubled_drawing_checked (checked : check (drawWord x height) = true) :
    check (drawWord (fun p => 2 * x p) height) = true := by
  let f (a : Nat) := 2 * a
  change check (drawWord (f ∘ x) (id ∘ height)) = true
  rw [drawWord_reindex]
  have preserve : CoordinateOrder (drawWord x height) f id :=
    ⟨fun {_ _} _ _ => by unfold f; omega, fun {_ _} _ _ => Iff.rfl⟩
  exact preserve.check_reindex.trans checked

/-- At a doubled ceiling cut, the side of a junction depends only on
whether its index precedes the gap in word order. -/
theorem CeilingCut.doubled_junction_side (cut : CeilingCut x g)
    (order : WordDrawingOrder x height) (j : Fin word.length) :
    DiagramCut.junctionSide (fun p => 2 * x p) (2 * cut.left + 1) j =
      if j.val < g.val then !goingRight word g.val else goingRight word g.val := by
  have facts := cut.word_point_le_iff order (markerPoint j)
  change x (markerPoint j) ≤ cut.left ↔
    if goingRight word g.val then j.val + 1 ≤ g.val else g.val < j.val + 1 at facts
  unfold DiagramCut.junctionSide
  cases heading : goingRight word g.val <;> by_cases before : j.val < g.val <;>
    simp only [heading, Bool.false_eq_true, Bool.not_false, Bool.not_true, before, ite_true, ite_false] at facts ⊢
  · exact decide_eq_true (by omega)
  · exact decide_eq_false (by omega)
  · exact decide_eq_false (by omega)
  · exact decide_eq_true (by omega)

/-- The only common tunnel of a doubled ceiling cut is the ceiling.
All other gaps belong to exactly one factor. -/
theorem CeilingCut.doubled_has_gap_iff (cut : CeilingCut x g)
    (order : WordDrawingOrder x height) (b : Bool) (p : Gap word) :
    DiagramCut.HasGap (fun q => 2 * x q) (2 * cut.left + 1) b p ↔
      if b = !goingRight word g.val then p.val ≤ g.val else g.val ≤ p.val := by
  have head := cut.word_point_le_iff order p.castSucc
  have tail := cut.word_point_le_iff order p.succ
  change (x p.castSucc ≤ cut.left ↔
    if goingRight word g.val then p.val ≤ g.val else g.val < p.val) at head
  change (x p.succ ≤ cut.left ↔
    if goingRight word g.val then p.val + 1 ≤ g.val else g.val < p.val + 1) at tail
  have width := order.gaps p
  cases b <;> cases dir : goingRight word g.val <;> cases heading : goingRight word p.val <;>
    simp only [DiagramCut.HasGap, gapLeft, gapRight, dir, heading, Bool.false_eq_true, Bool.true_eq_false,
      Bool.not_false, Bool.not_true, ite_true, ite_false] at head tail width ⊢ <;> omega

/-- The two unit intervals obtained by doubling an empty cut are both
crossed only by its ceiling gap. -/
def CeilingCut.doubled (cut : CeilingCut x g) (offset : Nat) (small : offset ≤ 1) :
    CeilingCut (fun p => 2 * x p) g where
  left := 2 * cut.left + offset
  inside := by
    have inside := cut.inside
    omega
  excludes := fun p ne => by
    rcases cut.excludes p ne with left | right
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)

/-- Every empty cut can be placed strictly between word points by
doubling the abscissas. Both resulting slices inherit the run checks. -/
theorem CeilingCut.doubled_run_conditions (cut : CeilingCut x g)
    (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (checked : check (drawWord x height) = true)
    {bound : Nat} (within : ∀ p, x p ≤ bound) :
    let runs := drawWord (fun p => 2 * x p) height
    let line := 2 * cut.left + 1
    RunConditions (slice runs 0 line) ∧ RunConditions (slice runs line (2 * bound)) := by
  exact (cut.doubled 0 (by decide)).run_conditions_at_internal_line (cut.doubled 1 (by decide))
    rfl (doubled_drawing_order order) injective (doubled_drawing_checked checked)
    (fun p => ⟨Nat.zero_le _, Nat.mul_le_mul_left 2 (within p)⟩)

/-- In the doubled drawing, the ceiling run is the only run meeting
the cut. -/
theorem CeilingCut.doubled_run_split (cut : CeilingCut x g)
    (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (checked : check (drawWord x height) = true) :
    let runs := drawWord (fun p => 2 * x p) height
    let line := 2 * cut.left + 1
    ∃ (pre post : List Run) (r : Run), runs = pre ++ r :: post ∧
      r.height = height (gapRun word g) ∧ r.left < line ∧ line < r.right ∧
      (∀ s ∈ pre ++ post, s.right < line ∨ line < s.left) := by
  let y (p : WordPoint word) := 2 * x p
  let runs := drawWord y height
  let line := 2 * cut.left + 1
  have drawing : WordDrawingOrder y height := doubled_drawing_order order
  have valid : check runs = true := doubled_drawing_checked checked
  obtain ⟨r, rm, rh, rl, rr⟩ := drawWord_run_of_gap_of_order drawing.gaps injective g
  have bounds := Horizontal.gap_in_run_span_of_gaps drawing.gaps g
  have inside := (cut.doubled 1 (by decide)).inside
  have loInside := (cut.doubled 0 (by decide)).inside.1
  have left : r.left < line := by
    rw [rl]
    exact bounds.1.trans_lt (Nat.lt_succ_of_le loInside)
  have right : line < r.right := rr ▸ inside.2.trans_le bounds.2
  have apart (s : Run) (sm : s ∈ runs) (ne : s ≠ r) : s.right < line ∨ line < s.left := by
    by_contra! straddle
    obtain ⟨p, _, sl, sr⟩ := drawWord_run_span_of_gaps drawing.gaps sm
    have sl' : s.left = 2 * x (runLeftPoint p).val := sl
    have sr' : s.right = 2 * x (runRightPoint p).val := sr
    have low : s.left ≤ 2 * cut.left := by dsimp [line] at straddle; omega
    have high : 2 * cut.left < s.right := by dsimp [line] at straddle; omega
    obtain ⟨a, b, member, al, br⟩ := s.segment_covering_unit low high
    obtain ⟨q, qh, qa, qb⟩ := DiagramSeparator.gap_of_segment drawing injective sm member
    have notCeiling : q ≠ g := fun eq => ne (drawWord_run_eq_of_height injective sm rm (qh.trans (eq ▸ rh.symm)))
    have classified := (cut.doubled 0 (by decide)).excludes q notCeiling
    change y (gapRight word q) ≤ 2 * cut.left ∨ 2 * cut.left < y (gapLeft word q) at classified
    exact classified.elim (fun h => br.not_ge (qb.trans_le h)) (fun h => al.not_gt (h.trans_eq qa.symm))
  obtain ⟨pre, post, split⟩ := List.append_of_mem rm
  change runs = pre ++ r :: post at split
  have noRepeat : ∀ s ∈ pre ++ post, s ≠ r := by
    intro s sm eq
    have nodup := heights_nodup_of_check valid
    rw [split] at nodup
    simp only [List.map_append, List.map_cons, List.nodup_append, List.nodup_cons] at nodup
    subst s
    rcases List.mem_append.mp sm with earlier | later
    · exact nodup.2.2 _ (List.mem_map_of_mem earlier) _ List.mem_cons_self rfl
    · exact nodup.2.1.1 (List.mem_map_of_mem later)
  refine ⟨pre, post, r, split, rh, left, right, fun s sm => apart s ?_ (noRepeat s sm)⟩
  rw [split]
  exact (List.mem_append.mp sm).elim (List.mem_append_left _)
    (fun h => List.mem_append_right _ (List.mem_cons_of_mem _ h))

private theorem doubled_run_bounds (order : WordDrawingOrder x height)
    {bound : Nat} (within : ∀ p, x p ≤ bound) :
    ∀ s ∈ drawWord (fun p => 2 * x p) height, 0 ≤ s.left ∧ s.right ≤ 2 * bound := by
  intro s sm
  obtain ⟨p, _, _, right⟩ := drawWord_run_span_of_gaps (doubled_drawing_order order).gaps sm
  exact ⟨Nat.zero_le _, right.trans_le (Nat.mul_le_mul_left 2 (within (runRightPoint p).val))⟩

private theorem doubled_cut_clear (cut : CeilingCut x g) (order : WordDrawingOrder x height) :
    ClearCut (drawWord (fun p => 2 * x p) height) (2 * cut.left + 1) := by
  intro s sm m mm eq
  obtain ⟨j, color, _, _, marker⟩ := drawWord_mark_origin_of_order (doubled_drawing_order order) sm mm
  have hp := (congrArg Prod.fst marker).symm.trans eq
  change 2 * x (markerPoint j) = 2 * cut.left + 1 at hp
  omega

/-- The slices at an empty ceiling cut retain both the connector
geometry and the horizontal run checks. -/
theorem CeilingCut.doubled_slice_conditions (cut : CeilingCut x g)
    (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (checked : check (drawWord x height) = true)
    {bound : Nat} (within : ∀ p, x p ≤ bound) :
    let runs := drawWord (fun p => 2 * x p) height
    let line := 2 * cut.left + 1
    (RunConnections (slice runs 0 line) ∧ RunConditions (slice runs 0 line)) ∧
      (RunConnections (slice runs line (2 * bound)) ∧ RunConditions (slice runs line (2 * bound))) := by
  let runs := drawWord (fun p => 2 * x p) height
  let line := 2 * cut.left + 1
  obtain ⟨pre, post, r, split, _, lo, hi, apart⟩ := cut.doubled_run_split order injective checked
  change runs = pre ++ r :: post at split
  have oldValid : check runs = true := doubled_drawing_checked checked
  have fresh : line ∉ stationAbscissas runs := by
    intro present
    dsimp [runs] at present
    rw [drawWord_stations] at present
    obtain ⟨p, _, hp⟩ := List.mem_map.mp present
    change 2 * x p = 2 * cut.left + 1 at hp
    omega
  have runBounds : ∀ s ∈ runs, 0 ≤ s.left ∧ s.right ≤ 2 * bound := doubled_run_bounds order within
  have clear : ClearCut runs line := doubled_cut_clear cut order
  have connections := RunConnections.slice_at_single_crossing (split ▸ oldValid)
    ⟨lo, hi⟩ (split ▸ runBounds) apart (split ▸ fresh) (split ▸ clear)
  rw [← split] at connections
  have conditions := cut.doubled_run_conditions order injective checked within
  exact ⟨⟨connections.1, conditions.1⟩, ⟨connections.2, conditions.2⟩⟩

private theorem length_finRange_before {k n : Nat} (within : k ≤ n) :
    ((List.finRange n).filter (fun j => j.val < k)).length = k := by
  induction n generalizing k with
  | zero => simp [Nat.eq_zero_of_le_zero within]
  | succ n ih =>
    by_cases before : k ≤ n
    · rw [List.finRange_succ_last, List.filter_append, List.length_append, List.filter_map, List.length_map]
      change ((List.finRange n).filter (fun j => j.val < k)).length +
        ([Fin.last n].filter (fun j => j.val < k)).length = k
      simp [ih before, Nat.not_lt_of_ge before]
    · have eq : k = n + 1 := by omega
      subst k
      rw [List.filter_eq_self.mpr (fun j _ => decide_eq_true j.isLt), List.length_finRange]

private theorem doubled_run_start_side (cut : CeilingCut x g)
    (order : WordDrawingOrder x height) (injective : Function.Injective height) {r : Run}
    (rm : r ∈ drawWord (fun p => 2 * x p) height) (hr : r.height = height (gapRun word g))
    (lo : r.left < 2 * cut.left + 1) (hi : 2 * cut.left + 1 < r.right) :
    (r.start < 2 * cut.left + 1) ↔ goingRight word g.val = true := by
  let line := 2 * cut.left + 1
  have drawing := doubled_drawing_order order
  obtain ⟨p, ph, start, finish⟩ := drawWord_run_endpoints rm
  have same := injective (ph.symm.trans hr)
  have dirEq : goingRight word p.val = goingRight word g.val :=
    congrArg (fun t : RunIndex word => t.val % 2 == 0) same
  have ends := runEndpoints_ordered_of_gaps (x := fun p => 2 * x p) drawing.gaps p
  change r.left < line at lo
  change line < r.right at hi
  simp only [Run.left, Run.right] at lo hi
  cases dir : goingRight word p.val
  · simp only [dir] at dirEq
    have direction : r.finish < r.start := by rw [start, finish]; simpa [runLeftPoint, runRightPoint, dir] using ends
    exact ⟨fun h => (by omega : False).elim, fun h => Bool.noConfusion (dirEq.trans h)⟩
  · have direction : r.start < r.finish := by rw [start, finish]; simpa [runLeftPoint, runRightPoint, dir] using ends
    exact ⟨fun _ => dirEq.symm.trans dir, fun _ => by omega⟩

/-- The slices at an empty ceiling cut read the prefix and suffix of
the original word at the ceiling's gap index. -/
theorem CeilingCut.doubled_words (cut : CeilingCut x g)
    (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (checked : check (drawWord x height) = true)
    {bound : Nat} (within : ∀ p, x p ≤ bound) :
    let runs := drawWord (fun p => 2 * x p) height
    let line := 2 * cut.left + 1
    let prefixRuns := if goingRight word g.val then slice runs 0 line else slice runs line (2 * bound)
    let suffixRuns := if goingRight word g.val then slice runs line (2 * bound) else slice runs 0 line
    RayDiagram.word prefixRuns = word.take g.val ∧ RayDiagram.word suffixRuns = word.drop g.val := by
  let y (p : WordPoint word) := 2 * x p
  let runs := drawWord y height
  let line := 2 * cut.left + 1
  have drawing : WordDrawingOrder y height := doubled_drawing_order order
  obtain ⟨pre, post, r, split, hr, lo, hi, apart⟩ := cut.doubled_run_split order injective checked
  change runs = pre ++ r :: post at split
  have rm : r ∈ runs := split.symm ▸ List.mem_append_right _ List.mem_cons_self
  have startSide : (r.start < line) ↔ goingRight word g.val = true :=
    doubled_run_start_side cut order injective rm hr lo hi
  have valid : check runs = true := doubled_drawing_checked checked
  let preRuns := if r.start < line then slice runs 0 line else slice runs line (2 * bound)
  let postRuns := if r.start < line then slice runs line (2 * bound) else slice runs 0 line
  have runBounds : ∀ s ∈ runs, 0 ≤ s.left ∧ s.right ≤ 2 * bound := doubled_run_bounds order within
  have clear : ClearCut runs line := doubled_cut_clear cut order
  have concat := word_slice_append_of_single_crossing (split ▸ valid)
    ⟨lo, hi⟩ (split ▸ runBounds) apart (split ▸ clear)
  rw [← split] at concat
  have read : word = RayDiagram.word preRuns ++ RayDiagram.word postRuns := by
    have reads : RayDiagram.word runs = word := word_drawWord_of_order drawing
    by_cases h : r.start < line <;> dsimp [line] at h <;>
      simpa only [preRuns, postRuns, line, h, ite_true, ite_false, reads] using concat
  have positions := junctionAbscissas_first_slice (split ▸ valid)
    ⟨lo, hi⟩ (split ▸ runBounds) apart
  rw [← split] at positions
  let isBefore (u : Nat) : Bool := if r.start < line then u < line else line < u
  have prefixPositions : junctionAbscissas preRuns = (junctionAbscissas runs).filter isBefore := by
    by_cases h : r.start < line <;> dsimp [line] at h <;>
      simpa only [preRuns, isBefore, line, h, ite_true, ite_false] using positions
  have length : (RayDiagram.word preRuns).length = g.val := by
    rw [← junctionAbscissas_length, prefixPositions]
    change ((junctionAbscissas (drawWord y height)).filter isBefore).length = g.val
    rw [junctionAbscissas_drawWord, List.filter_map, List.length_map]
    have membership : ∀ j : Fin word.length, (isBefore ∘ (y ∘ markerPoint)) j = decide (j.val < g.val) := by
      intro j
      have side := cut.word_point_le_iff order (markerPoint j)
      change x (markerPoint j) ≤ cut.left ↔
        if goingRight word g.val then j.val + 1 ≤ g.val else g.val < j.val + 1 at side
      apply Bool.eq_iff_iff.mpr
      cases dir : goingRight word g.val
      · have start : ¬ r.start < line := fun h => Bool.noConfusion (dir.symm.trans (startSide.mp h))
        simp only [dir, Bool.false_eq_true, ite_false] at side
        simp only [Function.comp_apply, isBefore, start, ite_false, decide_eq_true_eq, line, y]
        omega
      · have start := startSide.mpr dir
        simp only [dir, ite_true] at side
        simp only [Function.comp_apply, isBefore, start, ite_true, decide_eq_true_eq, line, y]
        omega
    rw [List.filter_congr (fun j _ => membership j)]
    exact length_finRange_before (Nat.le_of_lt_succ g.isLt)
  have prefixRead : RayDiagram.word preRuns = word.take g.val := by
    simpa only [← length, List.take_append_of_le_length (Nat.le_refl _), List.take_length] using (congrArg (List.take g.val) read).symm
  have suffixRead : RayDiagram.word postRuns = word.drop g.val := by
    simpa only [← length, List.drop_append, List.drop_length, Nat.sub_self, List.drop_zero, List.nil_append] using (congrArg (List.drop g.val) read).symm
  cases dir : goingRight word g.val
  · have start : ¬ r.start < line := fun h => Bool.noConfusion (dir.symm.trans (startSide.mp h))
    exact ⟨by simpa [preRuns, start] using prefixRead, by simpa [postRuns, start] using suffixRead⟩
  · have start := startSide.mpr dir
    exact ⟨by simpa [preRuns, start] using prefixRead, by simpa [postRuns, start] using suffixRead⟩

/-- The window on the chosen side of a cut, after doubling the
drawing's coordinates. -/
def CeilingCut.doubledWindow (cut : CeilingCut x g) (bound : Nat) (onLeft : Bool) : Nat × Nat :=
  if onLeft then (0, 2 * cut.left + 1) else (2 * cut.left + 1, 2 * bound)

private theorem doubled_slice_inputs (cut : CeilingCut x g)
    (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (checked : check (drawWord x height) = true)
    {bound : Nat} (within : ∀ p, x p ≤ bound) (onLeft : Bool) :
    let runs := drawWord (fun p => 2 * x p) height
    let window := cut.doubledWindow bound onLeft
    let clipped := slice runs window.1 window.2
    (∀ s ∈ clipped, ∀ p ∈ s.points, p ≤ 2 * bound) ∧
      RunConnections clipped ∧ RunConditions clipped ∧ clipped ≠ [] := by
  let runs := drawWord (fun p => 2 * x p) height
  let window := cut.doubledWindow bound onLeft
  let clipped := slice runs window.1 window.2
  have sides := cut.doubled_slice_conditions order injective checked within
  have conditions : RunConnections clipped ∧ RunConditions clipped := by
    cases onLeft
    · exact sides.2
    · exact sides.1
  have runBounds : ∀ s ∈ runs, 0 ≤ s.left ∧ s.right ≤ 2 * bound := doubled_run_bounds order within
  have points (s : Run) (mem : s ∈ clipped) (p : Nat) (pm : p ∈ s.points) : p ≤ 2 * bound := by
    have ordered := List.all_eq_true.mp conditions.2.ordered s mem
    have right := (s.point_between_edges ordered pm).2
    obtain ⟨t, original, positive, rfl⟩ := mem_slice.mp mem
    rw [(Run.clipped_bounds positive).2.1] at right
    exact right.trans ((Nat.min_le_right _ _).trans (runBounds t original).2)
  obtain ⟨pre, post, r, split, _, low, high, _⟩ := cut.doubled_run_split order injective checked
  change runs = pre ++ r :: post at split
  have rm : r ∈ runs := split.symm ▸ List.mem_append_right _ List.mem_cons_self
  have right := (runBounds r rm).2
  have positive : max window.1 r.left < min window.2 r.right := by
    cases onLeft <;> simp [window, CeilingCut.doubledWindow] <;> omega
  have member : r.clipped window.1 window.2 ∈ clipped := mem_slice.mpr ⟨r, rm, positive, rfl⟩
  change (∀ s ∈ clipped, ∀ p ∈ s.points, p ≤ 2 * bound) ∧
    RunConnections clipped ∧ RunConditions clipped ∧ clipped ≠ []
  exact ⟨points, conditions.1, conditions.2, fun eq => List.not_mem_nil (eq ▸ member)⟩

/-- Each slice has a checked drawing with the same gap indices after
normalizing its first run to point right. -/
theorem CeilingCut.doubled_slice_orientRight_checked (cut : CeilingCut x g)
    (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (checked : check (drawWord x height) = true)
    {bound : Nat} (within : ∀ p, x p ≤ bound) (onLeft : Bool) :
    let runs := drawWord (fun p => 2 * x p) height
    let window := cut.doubledWindow bound onLeft
    check (orientRight (slice runs window.1 window.2) (2 * bound)) = true := by
  obtain ⟨points, path, conditions, nonempty⟩ := doubled_slice_inputs cut order injective checked within onLeft
  exact check_orientRight points path conditions nonempty

/-- The normalized clipped drawing supplies all the indexed geometry
required for component assembly on its shorter word. -/
theorem CeilingCut.doubled_slice_indexed (cut : CeilingCut x g)
    (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (checked : check (drawWord x height) = true)
    {bound : Nat} (within : ∀ p, x p ≤ bound) (onLeft : Bool) :
    let runs := drawWord (fun p => 2 * x p) height
    let window := cut.doubledWindow bound onLeft
    let clipped := slice runs window.1 window.2
    let short := RayDiagram.word clipped
    ∃ (values : WordPoint short → Nat) (levels : RunIndex short → Nat),
      WordDrawingOrder values levels ∧ Function.Injective levels ∧
      (∀ {s t}, IsStation short s → values s = values t → s = t) ∧
      drawWord values levels = orientRight clipped (2 * bound) := by
  let runs := drawWord (fun p => 2 * x p) height
  let window := cut.doubledWindow bound onLeft
  let clipped := slice runs window.1 window.2
  let normalized := orientRight clipped (2 * bound)
  have valid : check normalized = true := cut.doubled_slice_orientRight_checked order injective checked within onLeft
  have geometry := exists_indexed_drawing_of_check valid
  have read : RayDiagram.word normalized = RayDiagram.word clipped := word_orientRight _ _
  dsimp only at geometry
  change ∃ (values : WordPoint (RayDiagram.word clipped) → Nat)
      (levels : RunIndex (RayDiagram.word clipped) → Nat),
    WordDrawingOrder values levels ∧ Function.Injective levels ∧
      (∀ {s t}, IsStation (RayDiagram.word clipped) s → values s = values t → s = t) ∧
      drawWord values levels = normalized
  exact read ▸ geometry

/-- An empty cut through one gap of a checked drawing gives solver
acceptance of the prefix and suffix at that gap. -/
theorem CeilingCut.solveWordCached_take_drop (cut : CeilingCut x g)
    (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (checked : check (drawWord x height) = true) :
    solveWordCached (word.take g.val) = true ∧ solveWordCached (word.drop g.val) = true := by
  classical
  let bound := Finset.univ.sup x
  have within (p : WordPoint word) : x p ≤ bound := Finset.le_sup (Finset.mem_univ p)
  let runs := drawWord (fun p => 2 * x p) height
  let clipped (b : Bool) := slice runs (cut.doubledWindow bound b).1 (cut.doubledWindow bound b).2
  have accept (b : Bool) : solveWordCached (RayDiagram.word (clipped b)) = true :=
    (AcceptedGap.solveWordCached_iff_diagram _).mpr ⟨orientRight (clipped b) (2 * bound),
      word_orientRight _ _, cut.doubled_slice_orientRight_checked order injective checked within b⟩
  have reads := cut.doubled_words order injective checked within
  cases dir : goingRight word g.val
  · exact ⟨(by simpa [dir] using reads.1) ▸ accept false, (by simpa [dir] using reads.2) ▸ accept true⟩
  · exact ⟨(by simpa [dir] using reads.1) ▸ accept true, (by simpa [dir] using reads.2) ▸ accept false⟩

/-- An empty ceiling cut yields checked drawings of the two factors
read towards the cut, both ending at horizontal extremes. -/
theorem CeilingCut.exists_extreme_finishes (cut : CeilingCut x g)
    (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (checked : check (drawWord x height) = true) :
    (∃ (pre : List Run) (last : Run), check (pre ++ [last]) = true ∧
      RayDiagram.word (pre ++ [last]) = word.take g.val ∧
      ∀ s ∈ pre, if last.forward then s.right < last.finish else last.finish < s.left) ∧
    (∃ (pre : List Run) (last : Run), check (pre ++ [last]) = true ∧
      RayDiagram.word (pre ++ [last]) = reverseWord (word.drop g.val) ∧
      ∀ s ∈ pre, if last.forward then s.right < last.finish else last.finish < s.left) := by
  classical
  let bound := Finset.univ.sup x
  have within (p : WordPoint word) : x p ≤ bound := Finset.le_sup (Finset.mem_univ p)
  let runs := drawWord (fun p => 2 * x p) height
  let line := 2 * cut.left + 1
  obtain ⟨before,after,r,split,level,lo,hi,apart⟩ := cut.doubled_run_split order injective checked
  change runs = before ++ r :: after at split
  have full : check (before ++ r :: after) = true := split ▸ doubled_drawing_checked checked
  have rm : r ∈ runs := split.symm ▸ List.mem_append_right _ List.mem_cons_self
  have bounds := doubled_run_bounds order within
  have sides := runs_on_sides_of_single_crossing full apart
  have direction := doubled_run_start_side cut order injective rm level lo hi
  let first := if r.start < line then (0,line) else (line,2 * bound)
  let second := if r.start < line then (line,2 * bound) else (0,line)
  let a := r.clipped first.1 first.2
  let b := r.clipped second.1 second.2
  have slices : slice runs first.1 first.2 = before ++ [a] ∧
      slice runs second.1 second.2 = b :: after := by
    rw [split]
    exact slice_eq_of_single_crossing full ⟨lo,hi⟩ (split ▸ bounds) apart
  have conditions := cut.doubled_slice_conditions order injective checked within
  have reads := cut.doubled_words order injective checked within
  have data :
      (RunConnections (before ++ [a]) ∧ RunConditions (before ++ [a]) ∧
        RayDiagram.word (before ++ [a]) = word.take g.val) ∧
      (RunConnections (b :: after) ∧ RunConditions (b :: after) ∧
        RayDiagram.word (b :: after) = word.drop g.val) := by
    rw [← slices.1, ← slices.2]
    by_cases start : r.start < line
    · simp only [first,second,start,↓reduceIte]
      have dir : goingRight word g.val = true := by simpa [line,start] using direction.symm
      simp only [dir,↓reduceIte] at reads
      exact ⟨⟨conditions.1.1,conditions.1.2,reads.1⟩,⟨conditions.2.1,conditions.2.2,reads.2⟩⟩
    · simp only [first,second,start,↓reduceIte]
      have dir : goingRight word g.val = false := by simpa [line,start] using direction.symm
      simp only [dir,Bool.false_eq_true,↓reduceIte] at reads
      exact ⟨⟨conditions.2.1,conditions.2.2,reads.1⟩,⟨conditions.1.1,conditions.1.2,reads.2⟩⟩
  have endpoints : a.finish = line ∧ b.start = line ∧ a.forward = r.forward ∧ b.forward = r.forward := by
    have extent := (bounds r rm).2
    simp only [Run.left,Run.right] at lo hi extent
    by_cases dir : r.start < r.finish
    · have start : r.start < line := by omega
      simp [a,b,first,second,start,Run.clipped,Run.forward,dir,Run.left,Run.right,
        min_eq_left dir.le,max_eq_right dir.le,
        min_eq_left (show line ≤ r.finish by omega),
        min_eq_right (show r.finish ≤ 2 * bound by omega),
        max_eq_left start.le,show line < r.finish by omega]
    · have start : ¬ r.start < line := by omega
      simp [a,b,first,second,start,Run.clipped,Run.forward,dir,Run.left,Run.right,
        min_eq_right (Nat.le_of_not_gt dir),max_eq_left (Nat.le_of_not_gt dir),
        min_eq_left (show line ≤ r.start by omega), max_eq_left (show r.finish ≤ line by omega),
        min_eq_right (show r.start ≤ 2 * bound by omega),
        show ¬ line < r.finish by omega]
  have head : ((before ++ [a]).head?.map Run.forward).getD false = true := by
    have simple := (geometryValid_of_check full).1
    simp only [simpleCenterline,Bool.and_eq_true] at simple
    have original := simple.1.1.1.1.1.2
    cases before <;> simpa [endpoints.2.2.1] using original
  have leftExtreme (s : Run) (sm : s ∈ before) :
      if a.forward then s.right < a.finish else a.finish < s.left := by
    have h := sides.1 s sm
    change (if r.start < line then s.right < line else line < s.left) at h
    rw [endpoints.1,endpoints.2.2.1]
    simp only [Run.left,Run.right] at lo hi
    by_cases dir : r.start < r.finish
    · simpa only [Run.forward,dir,decide_true,decide_false,Bool.false_eq_true,↓reduceIte,show r.start < line by omega] using h
    · simpa only [Run.forward,dir,decide_true,decide_false,Bool.false_eq_true,↓reduceIte,show ¬ r.start < line by omega] using h
  have rightExtreme (s : Run) (sm : s ∈ after) :
      if b.forward then b.start < s.left else s.right < b.start := by
    have h := sides.2 s sm
    change (if r.finish < line then s.right < line else line < s.left) at h
    rw [endpoints.2.1,endpoints.2.2.2]
    simp only [Run.left,Run.right] at lo hi
    by_cases dir : r.start < r.finish
    · simpa only [Run.forward,dir,decide_true,decide_false,Bool.false_eq_true,↓reduceIte,show ¬ r.finish < line by omega] using h
    · simpa only [Run.forward,dir,decide_true,decide_false,Bool.false_eq_true,↓reduceIte,show r.finish < line by omega] using h
  obtain ⟨pre,last,valid,read,extreme⟩ :=
    exists_check_reverseWord_of_extreme_start data.2.1 data.2.2.1 rightExtreme
  exact ⟨⟨before,a,data.1.1.check data.1.2.1 head,data.1.2.2,leftExtreme⟩,
    ⟨pre,last,valid,read.trans (congrArg reverseWord data.2.2.2),extreme⟩⟩

/-- The clipped segment lists use the original prefix and suffix gap
indices. Their common ceiling gap is split at the doubled cut. -/
theorem CeilingCut.doubled_slice_traversalData (cut : CeilingCut x g)
    (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (checked : check (drawWord x height) = true)
    {bound : Nat} (within : ∀ p, x p ≤ bound) :
    let y := fun p => 2 * x p
    let runs := drawWord y height
    let front := cut.doubledWindow bound (goingRight word g.val)
    let rear := cut.doubledWindow bound (!goingRight word g.val)
    let data := fun (runs : List Run) => (Segment.all runs).map (fun s => (s.run.height, s.traversalEndpoints))
    let line := 2 * cut.left + 1
    data (slice runs front.1 front.2) =
      (data runs).take g.val ++ [(height (gapRun word g), y g.castSucc, line)] ∧
    data (slice runs rear.1 rear.2) =
      (height (gapRun word g), line, y g.succ) :: (data runs).drop (g.val + 1) := by
  let y (p : WordPoint word) := 2 * x p
  let runs := drawWord y height
  let line := 2 * cut.left + 1
  let data (rs : List Run) := (Segment.all rs).map (fun s => (s.run.height, s.traversalEndpoints))
  let front := cut.doubledWindow bound (goingRight word g.val)
  let rear := cut.doubledWindow bound (!goingRight word g.val)
  let frontRuns := slice runs front.1 front.2
  let rearRuns := slice runs rear.1 rear.2
  obtain ⟨pre, post, r, split, hr, lo, hi, apart⟩ := cut.doubled_run_split order injective checked
  change runs = pre ++ r :: post at split
  have rm : r ∈ runs := split.symm ▸ List.mem_append_right _ List.mem_cons_self
  have startSide := doubled_run_start_side cut order injective rm hr lo hi
  have valid : check runs = true := doubled_drawing_checked checked
  have runBounds : ∀ s ∈ runs, 0 ≤ s.left ∧ s.right ≤ 2 * bound := doubled_run_bounds order within
  have clear : ClearCut runs line := doubled_cut_clear cut order
  obtain ⟨prefixData, suffixData, start, finish, old, first, second⟩ :=
    traversal_data_of_single_crossing (split ▸ valid) ⟨lo, hi⟩ (split ▸ runBounds) apart (split ▸ clear)
  rw [← split] at old first second
  have firstWindow : front = (if r.start < line then (0, line) else (line, 2 * bound)) := by
    simp only [front, CeilingCut.doubledWindow, line, startSide]
  have secondWindow : rear = (if r.start < line then (line, 2 * bound) else (0, line)) := by
    simp only [rear, CeilingCut.doubledWindow, line, startSide]
    cases goingRight word g.val <;> rfl
  have leftData : data frontRuns = prefixData ++ [(r.height, start, line)] :=
    (congrArg (fun win : Nat × Nat => data (slice runs win.1 win.2)) firstWindow).trans first
  have rightData : data rearRuns = (r.height, line, finish) :: suffixData :=
    (congrArg (fun win : Nat × Nat => data (slice runs win.1 win.2)) secondWindow).trans second
  have read : RayDiagram.word frontRuns = word.take g.val := by
    cases dir : goingRight word g.val <;>
      simpa [frontRuns, front, CeilingCut.doubledWindow, dir, runs, y, line] using
        (cut.doubled_words order injective checked within).1
  have nonempty : frontRuns ≠ [] := by
    intro empty
    rw [empty] at leftData
    simp [data, Segment.all] at leftData
  have length : prefixData.length = g.val := by
    have count := congrArg List.length leftData
    simp only [data, List.length_map, Segment.all_length nonempty, read, List.length_take,
      Nat.min_eq_left (Nat.le_of_lt_succ g.isLt), List.length_append, List.length_cons, List.length_nil] at count
    omega
  change data runs = prefixData ++ (r.height, start, finish) :: suffixData at old
  have list := (Segment.all_traversalData runs).trans (drawWord_traversalData (doubled_drawing_order order))
  change data runs = _ at list
  have bridge : start = y g.castSucc ∧ finish = y g.succ := by
    have same := congrArg (fun zs : List (Nat × Nat × Nat) => zs[g.val]?) (old.symm.trans list)
    have index : g.val < (List.finRange (word.length + 1)).length := by simpa using g.isLt
    have input : (List.finRange (word.length + 1))[g.val] = g := Fin.ext (by simp)
    have value : (prefixData ++ (r.height, start, finish) :: suffixData)[g.val]? =
        some (r.height, start, finish) := by simp [← length]
    change (prefixData ++ (r.height, start, finish) :: suffixData)[g.val]? =
      ((List.finRange (word.length + 1)).map (fun k => (height (gapRun word k), y k.castSucc, y k.succ)))[g.val]? at same
    rw [value, List.getElem?_map, List.getElem?_eq_getElem index, input] at same
    exact Prod.mk.inj (Prod.mk.inj (Option.some.inj same)).2
  have take : (data runs).take g.val = prefixData := by
    rw [old, ← length, List.take_append_of_le_length (Nat.le_refl _), List.take_length]
  have drop : (data runs).drop (g.val + 1) = suffixData := by
    rw [old, ← length, List.drop_append]
    simp
  change data frontRuns = (data runs).take g.val ++ [(height (gapRun word g), y g.castSucc, line)] ∧
    data rearRuns = (height (gapRun word g), line, y g.succ) :: (data runs).drop (g.val + 1)
  rw [take, drop, ← hr, ← bridge.1, ← bridge.2]
  exact ⟨leftData, rightData⟩

/-- On either side of an empty cut, clipping the doubled drawing
preserves every height-restricted overlap connection between retained
segments. In particular, a retained descendant of the ceiling remains
a descendant of its shortened piece. -/
theorem CeilingCut.doubled_slice_connectedBelow_iff (cut : CeilingCut x g)
    (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (checked : check (drawWord x height) = true) {bound : Nat} (within : ∀ p, x p ≤ bound)
    (onLeft : Bool) (h : Nat) :
    let runs := drawWord (fun p => 2 * x p) height
    let valid := RunConditions.of_check (doubled_drawing_checked checked)
    let window := cut.doubledWindow bound onLeft
    ∀ a b : Segment.InWindow runs window.1 window.2,
      (Segment.clip valid a).ConnectedBelow h (Segment.clip valid b) ↔ a.val.ConnectedBelow h b.val := by
  let y (p : WordPoint word) := 2 * x p
  let runs := drawWord y height
  let line := 2 * cut.left + 1
  have drawing : WordDrawingOrder y height := doubled_drawing_order order
  let root := gapSegment drawing injective g
  have limits (s : Segment runs) : 0 ≤ s.left ∧ s.right ≤ 2 * bound := by
    obtain ⟨p, hp⟩ := (gapSegment_bijective drawing injective).2 s
    have right : s.right = 2 * x (gapRight word p) :=
      (congrArg Segment.right hp).symm
    exact ⟨Nat.zero_le _, right.trans_le (Nat.mul_le_mul_left 2 (within _))⟩
  have cross : root.left < line ∧ line < root.right :=
    ⟨Nat.lt_succ_of_le (cut.doubled 0 (by decide)).inside.1, (cut.doubled 1 (by decide)).inside.2⟩
  have separate (s : Segment runs) (ne : s ≠ root) : s.right ≤ line ∨ line ≤ s.left := by
    obtain ⟨p, rfl⟩ := (gapSegment_bijective drawing injective).2 s
    have different : p ≠ g := fun eq => ne (congrArg (gapSegment drawing injective) eq)
    have split := (cut.doubled 1 (by decide)).excludes p different
    exact split.imp id Nat.le_of_lt
  have equiv := Segment.connectedBelow_clip_iff_of_single_crossing
    (RunConditions.of_check (doubled_drawing_checked checked)) limits cross separate onLeft h
  cases onLeft <;> exact equiv

private theorem doubled_connectedBelow_iff
    (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (a b : Gap word) (h : Nat) :
    (gapSegment (doubled_drawing_order order) injective a).ConnectedBelow h
        (gapSegment (doubled_drawing_order order) injective b) ↔
      (gapSegment order injective a).ConnectedBelow h (gapSegment order injective b) := by
  let old := gapSegment order injective
  let new := gapSegment (doubled_drawing_order order) injective
  let oldEquiv := Equiv.ofBijective old (gapSegment_bijective order injective)
  let newEquiv := Equiv.ofBijective new (gapSegment_bijective (doubled_drawing_order order) injective)
  let reindex := oldEquiv.symm.trans newEquiv
  have image (p : Gap word) : reindex (old p) = new p := by simp [reindex, oldEquiv, newEquiv]
  have sameHeight (p : Segment (drawWord x height)) : (reindex p).height = p.height := by
    obtain ⟨q, rfl⟩ := (gapSegment_bijective order injective).2 p
    change (reindex (old q)).height = (old q).height
    rw [image]
    simp only [new, old, Segment.height, gapSegment_height]
  have sameEdge (p q : Segment (drawWord x height)) :
      (reindex p).OverlapsBelow h (reindex q) ↔ p.OverlapsBelow h q := by
    simp only [Segment.OverlapsBelow, sameHeight]
    apply and_congr_right
    intro _
    apply and_congr_right
    intro _
    obtain ⟨r, rfl⟩ := (gapSegment_bijective order injective).2 p
    obtain ⟨s, rfl⟩ := (gapSegment_bijective order injective).2 q
    change (reindex (old r)).Overlaps (reindex (old s)) ↔ _
    rw [image, image]
    change (2 * x (gapLeft word r) < 2 * x (gapRight word s) ∧
      2 * x (gapLeft word s) < 2 * x (gapRight word r)) ↔ GapOverlap x r s
    unfold GapOverlap
    omega
  change (new a).ConnectedBelow h (new b) ↔ (old a).ConnectedBelow h (old b)
  rw [← image a, ← image b]
  simp only [Segment.ConnectedBelow, sameHeight]
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  constructor
  · intro path
    have invEdge p q (edge : p.OverlapsBelow h q) :
        (reindex.symm p).OverlapsBelow h (reindex.symm q) :=
      (sameEdge (reindex.symm p) (reindex.symm q)).mp (by simpa only [Equiv.apply_symm_apply] using edge)
    simpa only [Function.onFun, Equiv.symm_apply_apply] using
      (Relation.ReflTransGen.lift reindex.symm invEdge (reindex (old a)) (reindex (old b)) path)
  · intro path
    exact Relation.ReflTransGen.lift reindex (fun p q => (sameEdge p q).mpr) (old a) (old b) path

/-- The piece of an original gap in the doubled window on its side.
The ceiling gap itself has a nonempty piece in both windows. -/
noncomputable def CeilingCut.doubled_retained_gap (cut : CeilingCut x g)
    (order : WordDrawingOrder x height) (injective : Function.Injective height)
    {bound : Nat} (within : ∀ p, x p ≤ bound) (onLeft : Bool) (p : Gap word)
    (kept : p = g ∨ if onLeft then x (gapRight word p) ≤ cut.left else cut.left < x (gapLeft word p)) :
    let window := cut.doubledWindow bound onLeft
    Segment.InWindow (drawWord (fun p => 2 * x p) height) window.1 window.2 := by
  refine ⟨gapSegment (doubled_drawing_order order) injective p, ?_⟩
  change max (cut.doubledWindow bound onLeft).1 (2 * x (gapLeft word p)) <
    min (cut.doubledWindow bound onLeft).2 (2 * x (gapRight word p))
  have inside := cut.inside
  have low := within (gapLeft word p)
  have high := within (gapRight word p)
  have width := order.gaps p
  cases onLeft <;> simp only [CeilingCut.doubledWindow, Bool.false_eq_true, ite_false, ite_true, Nat.zero_le, Nat.max_eq_right] at kept ⊢ <;>
    rcases kept with rfl | side <;> omega

/-- The retained piece of a gap has the original traversal index in
the prefix, or that index minus the ceiling index in the suffix. -/
theorem CeilingCut.doubled_retained_gap_traversalIndex (cut : CeilingCut x g)
    (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (checked : check (drawWord x height) = true) {bound : Nat} (within : ∀ p, x p ≤ bound)
    (onLeft : Bool) (p : Gap word)
    (kept : p = g ∨ if onLeft then x (gapRight word p) ≤ cut.left else cut.left < x (gapLeft word p)) :
    let runs := drawWord (fun p => 2 * x p) height
    let window := cut.doubledWindow bound onLeft
    let clipped := slice runs window.1 window.2
    let atIndex := if onLeft == goingRight word g.val then p.val else p.val - g.val
    ∃ inside : atIndex < (Segment.all clipped).length,
      (Segment.all clipped)[atIndex]'inside =
        Segment.clip (RunConditions.of_check (doubled_drawing_checked checked))
          (cut.doubled_retained_gap order injective within onLeft p kept) := by
  let y (p : WordPoint word) := 2 * x p
  let runs := drawWord y height
  let data (rs : List Run) := (Segment.all rs).map (fun s => (s.height, s.traversalEndpoints))
  let line := 2 * cut.left + 1
  let window := cut.doubledWindow bound onLeft
  let clipped := slice runs window.1 window.2
  let atIndex := if onLeft == goingRight word g.val then p.val else p.val - g.val
  have drawOrder := doubled_drawing_order order
  have valid : check runs = true := doubled_drawing_checked checked
  let keep := cut.doubled_retained_gap order injective within onLeft p kept
  let piece := Segment.clip (RunConditions.of_check valid) keep
  have endpoints : keep.val.traversalEndpoints = (y p.castSucc, y p.succ) :=
    gapSegment_traversalEndpoints drawOrder injective valid p
  have directed :
      piece.traversalEndpoints =
        (min window.2 (max window.1 (y p.castSucc)), min window.2 (max window.1 (y p.succ))) := by
    have clamped := Segment.clip_traversalEndpoints (RunConditions.of_check valid) keep
    rw [endpoints] at clamped
    exact clamped
  have level : piece.height = height (gapRun word p) := by
    rw [Segment.clip_height]
    exact gapSegment_height drawOrder injective p
  have allData : data runs =
      (List.finRange (word.length + 1)).map (fun k => (height (gapRun word k), y k.castSucc, y k.succ)) :=
    (Segment.all_traversalData runs).trans (drawWord_traversalData drawOrder)
  have original : (data runs)[p.val]? = some (height (gapRun word p), y p.castSucc, y p.succ) := by
    have index : p.val < (List.finRange (word.length + 1)).length := by simpa using p.isLt
    have input : (List.finRange (word.length + 1))[p.val] = p := Fin.ext (by simp)
    rw [allData, List.getElem?_map, List.getElem?_eq_getElem index, input]
    rfl
  have pos : if onLeft == goingRight word g.val then p.val ≤ g.val else g.val ≤ p.val := by
    rcases kept with rfl | side
    · split <;> exact le_rfl
    have start := cut.word_point_le_iff order p.castSucc
    have finish := cut.word_point_le_iff order p.succ
    change (x p.castSucc ≤ cut.left ↔
      if goingRight word g.val then p.val ≤ g.val else g.val < p.val) at start
    change (x p.succ ≤ cut.left ↔
      if goingRight word g.val then p.val + 1 ≤ g.val else g.val < p.val + 1) at finish
    have width := order.gaps p
    cases onLeft <;> cases dir : goingRight word g.val <;> cases travel : goingRight word p.val <;>
      simp [dir, travel, gapLeft, gapRight] at side width start finish ⊢ <;> omega
  have conditions : RunConditions clipped := by
    cases onLeft
    · exact (cut.doubled_run_conditions order injective checked within).2
    · exact (cut.doubled_run_conditions order injective checked within).1
  have slicing := cut.doubled_slice_traversalData order injective checked within
  have prefixLength : ((data runs).take g.val).length = g.val := by
    simp only [allData, List.length_take, List.length_map, List.length_finRange]
    exact Nat.min_eq_left (Nat.le_of_lt g.isLt)
  have actual : (data clipped)[atIndex]? = some (piece.height, piece.traversalEndpoints) := by
    have bounds : cut.left < bound := cut.inside.2.trans_le (within (gapRight word g))
    have lower := within p.castSucc
    have upper := within p.succ
    have width := order.gaps p
    have ceiling := cut.inside
    have extractFirst (side : onLeft = goingRight word g.val) :
        data clipped = (data runs).take g.val ++ [(height (gapRun word g), y g.castSucc, line)] := by
      have win : window = cut.doubledWindow bound (goingRight word g.val) := congrArg (cut.doubledWindow bound) side
      exact (congrArg (fun w : Nat × Nat => data (slice runs w.1 w.2)) win).trans slicing.1
    have extractSecond (side : onLeft = !goingRight word g.val) :
        data clipped = (height (gapRun word g), line, y g.succ) :: (data runs).drop (g.val + 1) := by
      have win : window = cut.doubledWindow bound (!goingRight word g.val) := congrArg (cut.doubledWindow bound) side
      exact (congrArg (fun w : Nat × Nat => data (slice runs w.1 w.2)) win).trans slicing.2
    by_cases before : onLeft = goingRight word g.val
    · have bit : (onLeft == goingRight word g.val) = true := beq_iff_eq.mpr before
      have le : p.val ≤ g.val := by simpa only [bit, ite_true] using pos
      rw [extractFirst before, show atIndex = p.val by simp [atIndex, bit], level, directed]
      by_cases eq : p = g
      · subst p
        have subs := (List.getElem?_append_right (l₁ := (data runs).take g.val)
          (l₂ := [(height (gapRun word g), y g.castSucc, line)]) (i := g.val) prefixLength.le)
        rw [subs, prefixLength, Nat.sub_self, List.getElem?_cons_zero]
        congr 2
        cases onLeft <;> simp_all [y, window, line, CeilingCut.doubledWindow, gapLeft, gapRight] <;> omega
      · have earlier : p.val < g.val := lt_of_le_of_ne le (Fin.val_injective.ne eq)
        rw [List.getElem?_append_left (by simpa only [prefixLength] using earlier),
          List.getElem?_take_of_lt earlier, original]
        have outside := kept.resolve_left eq
        congr 2
        cases onLeft <;> cases direction : goingRight word p.val <;>
          simp [y, window, CeilingCut.doubledWindow, direction, gapLeft, gapRight] at outside width ⊢ <;> omega
    · have other : onLeft = !goingRight word g.val := by
        cases onLeft <;> cases dir : goingRight word g.val <;> simp_all
      have bit : (onLeft == goingRight word g.val) = false := Bool.eq_false_iff.mpr (fun e => before (beq_iff_eq.mp e))
      have le : g.val ≤ p.val := by simpa only [bit, Bool.false_eq_true, ite_false] using pos
      rw [extractSecond other, show atIndex = p.val - g.val by simp [atIndex, bit], level, directed]
      by_cases eq : p = g
      · subst p
        rw [Nat.sub_self, List.getElem?_cons_zero]
        congr 2
        cases onLeft <;> simp_all [y, window, line, CeilingCut.doubledWindow, gapLeft, gapRight] <;> omega
      · have later : g.val < p.val := lt_of_le_of_ne le (Fin.val_injective.ne (Ne.symm eq))
        have index : p.val - g.val = (p.val - (g.val + 1)) + 1 := by omega
        rw [index, List.getElem?_cons_succ, List.getElem?_drop,
          show g.val + 1 + (p.val - (g.val + 1)) = p.val by omega, original]
        have outside := kept.resolve_left eq
        congr 2
        cases onLeft <;> cases direction : goingRight word p.val <;>
          simp [y, window, CeilingCut.doubledWindow, direction, gapLeft, gapRight] at outside width ⊢ <;> omega
  change ∃ inside : atIndex < (Segment.all clipped).length, (Segment.all clipped)[atIndex]'inside = piece
  change ((Segment.all clipped).map (fun s => (s.height, s.traversalEndpoints)))[atIndex]? = _ at actual
  rw [List.getElem?_map] at actual
  by_cases inside : atIndex < (Segment.all clipped).length
  · rw [List.getElem?_eq_getElem inside, Option.map_some, Option.some.injEq] at actual
    exact ⟨inside, Segment.eq_of_traversalData conditions (congrArg Prod.fst actual) (congrArg Prod.snd actual)⟩
  · simp [List.getElem?_eq_none_iff.mpr (Nat.le_of_not_gt inside)] at actual

/-- Normalizing the clipped drawing preserves its overlap components.
Every retained word gap corresponds to the same traversal index before
and after normalization. -/
theorem CeilingCut.doubled_slice_orientRight_equiv_with_endpoints (cut : CeilingCut x g)
    (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (checked : check (drawWord x height) = true)
    {bound : Nat} (within : ∀ p, x p ≤ bound) (onLeft : Bool) :
    let runs := drawWord (fun p => 2 * x p) height
    let window := cut.doubledWindow bound onLeft
    let clipped := slice runs window.1 window.2
    let normalized := orientRight clipped (2 * bound)
    let valid := cut.doubled_slice_orientRight_checked order injective checked within onLeft
    ∃ e : Segment clipped ≃ Segment normalized,
      (∀ a, (e a).height = a.height) ∧
      (∀ a b, (e a).Overlaps (e b) ↔ a.Overlaps b) ∧
      (∀ a b, (e a).Within (e b) ↔ a.Within b) ∧
      (∀ (p : Gap word)
        (kept : p = g ∨ if onLeft then x (gapRight word p) ≤ cut.left else cut.left < x (gapLeft word p)),
        ∃ j : Fin ((RayDiagram.word normalized).length + 1),
          j.val = (if onLeft == goingRight word g.val then p.val else p.val - g.val) ∧
          e (Segment.clip (RunConditions.of_check (doubled_drawing_checked checked))
            (cut.doubled_retained_gap order injective within onLeft p kept)) = Segment.ofColumn valid j) ∧
      ∀ s, let point (t : Nat) := if (clipped.head?.map Run.forward).getD false then t else 2 * bound - t
        (e s).traversalEndpoints = (point s.traversalEndpoints.1, point s.traversalEndpoints.2) := by
  let runs := drawWord (fun p => 2 * x p) height
  let window := cut.doubledWindow bound onLeft
  let clipped := slice runs window.1 window.2
  let normalized := orientRight clipped (2 * bound)
  obtain ⟨points, path, conditions, nonempty⟩ := doubled_slice_inputs cut order injective checked within onLeft
  obtain ⟨e, heights, overlaps, relates, atIndex, ends⟩ := Segment.exists_orientRight_equiv_with_endpoints points path conditions nonempty
  refine ⟨e, heights, overlaps, relates, ?_, ends⟩
  intro p kept
  let k := if onLeft == goingRight word g.val then p.val else p.val - g.val
  let valid := cut.doubled_slice_orientRight_checked order injective checked within onLeft
  have nonempty' : normalized ≠ [] := by
    intro eq
    change check normalized = true at valid
    rw [eq] at valid
    cases valid
  obtain ⟨old, atOld⟩ := cut.doubled_retained_gap_traversalIndex order injective checked within onLeft p kept
  have length : (Segment.all normalized).length = (Segment.all clipped).length :=
    Segment.orientRight_length clipped (2 * bound)
  have next : k < (Segment.all normalized).length := length.symm ▸ old
  let j := Fin.cast (Segment.all_length nonempty') (⟨k, next⟩ : Fin (Segment.all normalized).length)
  refine ⟨j, rfl, ?_⟩
  have atNew : e ((Segment.all clipped)[k]'old) = (Segment.all normalized)[k]'next := atIndex k old next
  change e (Segment.clip _ _) = (Segment.all normalized)[k]'next
  exact (congrArg e atOld).symm.trans atNew

theorem CeilingCut.doubled_slice_orientRight_equiv (cut : CeilingCut x g)
    (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (checked : check (drawWord x height) = true)
    {bound : Nat} (within : ∀ p, x p ≤ bound) (onLeft : Bool) :
    let runs := drawWord (fun p => 2 * x p) height
    let window := cut.doubledWindow bound onLeft
    let clipped := slice runs window.1 window.2
    let normalized := orientRight clipped (2 * bound)
    let valid := cut.doubled_slice_orientRight_checked order injective checked within onLeft
    ∃ e : Segment clipped ≃ Segment normalized,
      (∀ a, (e a).height = a.height) ∧
      (∀ a b, (e a).Overlaps (e b) ↔ a.Overlaps b) ∧
      (∀ a b, (e a).Within (e b) ↔ a.Within b) ∧
      ∀ (p : Gap word)
        (kept : p = g ∨ if onLeft then x (gapRight word p) ≤ cut.left else cut.left < x (gapLeft word p)),
        ∃ j : Fin ((RayDiagram.word normalized).length + 1),
          j.val = (if onLeft == goingRight word g.val then p.val else p.val - g.val) ∧
          e (Segment.clip (RunConditions.of_check (doubled_drawing_checked checked))
            (cut.doubled_retained_gap order injective within onLeft p kept)) = Segment.ofColumn valid j := by
  obtain ⟨e, heights, overlaps, relates, columns, _⟩ :=
    cut.doubled_slice_orientRight_equiv_with_endpoints order injective checked within onLeft
  exact ⟨e, heights, overlaps, relates, columns⟩

/-- A gap belongs to the same height-restricted component as another
gap exactly when their retained pieces do in the corresponding slice. -/
theorem CeilingCut.doubled_retained_gap_connectedBelow_iff (cut : CeilingCut x g)
    (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (checked : check (drawWord x height) = true)
    {bound : Nat} (within : ∀ p, x p ≤ bound) (onLeft : Bool) (h : Nat) {a b : Gap word}
    (aKept : a = g ∨ if onLeft then x (gapRight word a) ≤ cut.left else cut.left < x (gapLeft word a))
    (bKept : b = g ∨ if onLeft then x (gapRight word b) ≤ cut.left else cut.left < x (gapLeft word b)) :
    let valid := RunConditions.of_check (doubled_drawing_checked checked)
    let ac := Segment.clip valid (cut.doubled_retained_gap order injective within onLeft a aKept)
    let bc := Segment.clip valid (cut.doubled_retained_gap order injective within onLeft b bKept)
    ac.ConnectedBelow h bc ↔ (gapSegment order injective a).ConnectedBelow h (gapSegment order injective b) := by
  exact (cut.doubled_slice_connectedBelow_iff order injective checked within onLeft h _ _).trans
    (doubled_connectedBelow_iff order injective a b h)

/-- Every clipped segment can be indexed by a retained gap of the
original word. -/
theorem CeilingCut.exists_retained_gap_of_slice_segment (cut : CeilingCut x g)
    (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (checked : check (drawWord x height) = true)
    {bound : Nat} (within : ∀ p, x p ≤ bound) (onLeft : Bool) :
    let runs := drawWord (fun p => 2 * x p) height
    let valid := RunConditions.of_check (doubled_drawing_checked checked)
    let window := cut.doubledWindow bound onLeft
    ∀ s : Segment (slice runs window.1 window.2),
      ∃ (p : Gap word)
        (kept : p = g ∨ if onLeft then x (gapRight word p) ≤ cut.left else cut.left < x (gapLeft word p)),
        Segment.clip valid (cut.doubled_retained_gap order injective within onLeft p kept) = s := by
  intro runs valid window s
  obtain ⟨⟨old, wide⟩, eq⟩ := Segment.clip_surjective valid s
  let drawing := doubled_drawing_order order
  obtain ⟨p, hp⟩ := (gapSegment_bijective drawing injective).2 old
  have pl : old.left = 2 * x (gapLeft word p) := (congrArg Segment.left hp).symm
  have pr : old.right = 2 * x (gapRight word p) := (congrArg Segment.right hp).symm
  have kept : p = g ∨ if onLeft then x (gapRight word p) ≤ cut.left else cut.left < x (gapLeft word p) := by
    by_cases same : p = g
    · exact Or.inl same
    · refine Or.inr ?_
      have sides := cut.excludes p same
      change max (cut.doubledWindow bound onLeft).1 old.left <
        min (cut.doubledWindow bound onLeft).2 old.right at wide
      rw [pl, pr] at wide
      cases onLeft <;> simp [CeilingCut.doubledWindow] at wide ⊢ <;> omega
  refine ⟨p, kept, ?_⟩
  have sameInput : cut.doubled_retained_gap order injective within onLeft p kept = ⟨old, wide⟩ := Subtype.ext hp
  rw [sameInput]
  exact eq

/-- Clipping preserves which retained gaps lie in the component of a
maximal uncovered ceiling. Its shortened segment remains the root
of that component in either slice. -/
theorem CeilingCut.doubled_slice_ceiling_root (cut : CeilingCut x g)
    {first : Bool} (blocks : Blocks first x) {i : Fin (blocks.boundaries + 1)}
    (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (checked : check (drawWord x height) = true)
    (top : ∀ a b : Gap word, blocks.index a = blocks.index b ↔
      Segment.topComponent checked (gapSegment order injective a) =
        Segment.topComponent checked (gapSegment order injective b))
    (gm : g ∈ blocks.columns i)
    (highest : ∀ p ∈ blocks.columns i, p ≠ g → height (gapRun word p) < height (gapRun word g))
    {bound : Nat} (within : ∀ p, x p ≤ bound) (onLeft : Bool) :
    let valid := RunConditions.of_check (doubled_drawing_checked checked)
    let ceiling := Segment.clip valid (cut.doubled_retained_gap order injective within onLeft g (Or.inl rfl))
    ceiling.IsTop ∧
      ∀ (p : Gap word)
        (kept : p = g ∨ if onLeft then x (gapRight word p) ≤ cut.left else cut.left < x (gapLeft word p)),
        (Segment.clip valid (cut.doubled_retained_gap order injective within onLeft p kept)).Within ceiling ↔
          p ∈ blocks.columns i := by
  intro valid ceiling
  have root := blocks.highest_gap_eq_top_root checked top gm (fun {_} => highest _)
  have belongs (p : Gap word)
      (kept : p = g ∨ if onLeft then x (gapRight word p) ≤ cut.left else cut.left < x (gapLeft word p)) :
      (Segment.clip valid (cut.doubled_retained_gap order injective within onLeft p kept)).Within ceiling ↔
        p ∈ blocks.columns i := by
    have ceilingHeight : ceiling.height = (gapSegment order injective g).height := by
      change (Segment.clip valid (cut.doubled_retained_gap order injective within onLeft g (Or.inl rfl))).height = _
      rw [Segment.clip_height]
      simp only [CeilingCut.doubled_retained_gap, Segment.height, gapSegment_height]
    rw [Segment.Within, ceilingHeight]
    refine (cut.doubled_retained_gap_connectedBelow_iff order injective checked within onLeft _
      kept (Or.inl rfl)).trans ?_
    change (gapSegment order injective p).Within (gapSegment order injective g) ↔ p ∈ blocks.columns i
    constructor
    · intro inCeiling
      have same := Segment.topComponent_eq_of_within checked (root ▸ inCeiling)
      exact blocks.mem_columns.mpr ((blocks.mem_columns.mp gm).trans ((top p g).mpr same).symm)
    · intro pm
      have same := (top p g).mp ((blocks.mem_columns.mp pm).symm.trans (blocks.mem_columns.mp gm))
      rw [root, ← same]
      exact Segment.within_topComponent checked _
  refine ⟨?_, belongs⟩
  intro s hs
  obtain ⟨p, kept, rfl⟩ := cut.exists_retained_gap_of_slice_segment order injective checked within onLeft s
  have conn : ceiling.ConnectedBelow (gapSegment order injective p).height
      (Segment.clip valid (cut.doubled_retained_gap order injective within onLeft p kept)) := by
    rw [Segment.Within, Segment.clip_height] at hs
    simpa only [CeilingCut.doubled_retained_gap, Segment.height, gapSegment_height] using hs
  have original : (gapSegment order injective g).Within (gapSegment order injective p) :=
    (cut.doubled_retained_gap_connectedBelow_iff order injective checked within onLeft _
      (Or.inl rfl) kept).mp conn
  have oldTop : (gapSegment order injective g).IsTop :=
    root.symm ▸ (Segment.topComponent checked (gapSegment order injective g)).property
  have same := (gapSegment_bijective order injective).1 (oldTop _ original)
  subst p
  rfl

end MapFolding.ComponentAssembly
