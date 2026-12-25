import MapFolding.InitialRunCeiling
import MapFolding.CeilingCapOrders

namespace MapFolding.ComponentAssembly

open GluingCandidate RayDiagram RayDiagram.Segment RayFaceAccounting StackAssembly TunnelInsertion

private theorem middle_run_conditions {lead trail : Run} {middle : List Run}
    (checked : check (lead :: middle ++ [trail]) = true)
    (upper : ∀ s ∈ middle, s.height < lead.height ∧ s.height < trail.height) :
    RunConditions middle := by
  have rearrange : (lead :: middle ++ [trail]).Perm (middle ++ [lead, trail]) := by
    simpa only [List.singleton_append, List.append_assoc] using
      (List.perm_append_comm (l₁ := [lead]) (l₂ := middle)).append_right [trail]
  apply ((RunConditions.of_check checked).perm rearrange).prefix_of_no_lower_overlap
  intro r rm s sm low
  have heights := upper r rm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at sm
  rcases sm with rfl | rfl
  · exact (heights.1.not_gt low).elim
  · exact (heights.2.not_gt low).elim

private theorem word_append_higher_run {middle : List Run} {r : Run}
    (nonempty : middle ≠ []) (unmarked : r.marks = [])
    (upper : ∀ s ∈ middle, s.height < r.height) :
    word (middle ++ [r]) = word middle ++ [Junction.west] := by
  induction middle with
  | nil => contradiction
  | cons s tail ih =>
    cases tail with
    | nil =>
      have low : s.height < r.height := upper s (by simp)
      simp [word, unmarked, ite_eq_right low.not_gt]
    | cons t tail =>
      have rest := ih (by simp) (fun seg sm => upper seg (by simp [sm]))
      simp only [List.cons_append, word] at rest ⊢
      rw [rest]
      simp only [List.append_assoc]

private theorem word_of_two_higher_ends {lead trail : Run} {middle : List Run}
    (nonempty : middle ≠ []) (left : lead.marks = []) (right : trail.marks = [])
    (upper : ∀ s ∈ middle, s.height < lead.height ∧ s.height < trail.height) :
    word (lead :: middle ++ [trail]) = [Junction.east] ++ word middle ++ [Junction.west] := by
  have suffix := word_append_higher_run nonempty right (fun s sm => (upper s sm).2)
  cases middle with
  | nil => contradiction
  | cons r rest =>
    have top : r.height < lead.height := (upper r (by simp)).1
    change lead.marks.map _ ++ [if r.height < lead.height then Junction.east else Junction.west] ++ (word (r :: rest ++ [trail])) = _
    rw [left, ite_eq_left top, suffix]
    simp only [List.map_nil, List.nil_append, List.append_assoc]

private theorem ofColumn_of_middle {lead trail : Run} {middle : List Run}
    (checked : check (lead :: middle ++ [trail]) = true) (unmarked : lead.marks = [])
    {i : Nat} (im : i < (all middle).length)
    (p : Gap (word (lead :: middle ++ [trail]))) (atP : p.val = 1 + i) :
    (((all middle)[i]'im).ofPrefix (post := [trail])).ofTail (r := lead) = ofColumn checked p := by
  let data {runs : List Run} (s : Segment runs) := (s.run.height, s.traversalEndpoints)
  let headData := (lead.height, lead.start, lead.finish)
  let tailData := ([trail] : List Run).flatMap (fun r => (r.points.zip r.points.tail).map (r.height, ·))
  have read : (all (lead :: middle ++ [trail])).map data =
      headData :: ((all middle).map data ++ tailData) := by
    unfold data headData tailData
    rw [all_traversalData, all_traversalData]
    simp only [List.flatMap_cons, List.flatMap_append, Run.points, unmarked, List.map_nil, List.nil_append,
      List.tail_cons, List.zip_cons_cons, List.zip_nil_right, List.map_cons, List.cons_append]
  have fullBound : p.val < (all (lead :: middle ++ [trail])).length := by
    rw [all_length (by simp)]
    exact p.isLt
  have indexed := congrArg (fun xs : List (Nat × Nat × Nat) => xs[p.val]?) read
  have old : ((all (lead :: middle ++ [trail])).map data)[p.val]? = some (data (ofColumn checked p)) := by
    rw [List.getElem?_map, List.getElem?_eq_getElem fullBound]
    rfl
  have inside : (headData :: ((all middle).map data ++ tailData))[p.val]? = some (data ((all middle)[i]'im)) := by
    rw [atP, Nat.add_comm 1 i, List.getElem?_cons_succ,
      List.getElem?_append_left (by simpa only [List.length_map] using im),
      List.getElem?_map, List.getElem?_eq_getElem im]
    rfl
  have equal := Option.some.inj (old.symm.trans (indexed.trans inside))
  exact eq_of_traversalData (RunConditions.of_check checked) (congrArg Prod.fst equal.symm)
    (congrArg Prod.snd equal.symm)

/-- A partial wall order on the interior columns preserves the
nesting of their overlapping gaps. -/
def HasLowerOrderBetweenTerminalCeilings {w : List Junction} (first : Bool)
    (x : WordPoint w → Nat) (h : RunIndex w → Nat) : Prop :=
  let cols := (Finset.univ.erase 0).erase (Fin.last w.length)
  ∃ base : PartialWallOrder first w.get cols,
    ∀ p ∈ cols, ∀ q ∈ cols, h (gapRun w p) < h (gapRun w q) → GapOverlap x p q →
      InsideTunnel (coordinateInterval base.coord p) (coordinateInterval base.coord q)

/-- Removing two higher unmarked terminal runs gives an inductively
smaller word whose wall order preserves all retained overlap nesting. -/
private theorem exists_lower_order_between_higher_terminal_runs {w : List Junction} {first : Bool}
    {x : WordPoint w → Nat} {h : RunIndex w → Nat}
    (order : WordDrawingOrder x h) (injective : Function.Injective h)
    (checked : check (drawWord x h) = true)
    {lead trail : Run} {middle : List Run}
    (drawn : drawWord x h = lead :: middle ++ [trail]) (someRun : middle ≠ [])
    (left : lead.marks = []) (right : trail.marks = [])
    (upper : ∀ s ∈ middle, s.height < lead.height ∧ s.height < trail.height)
    (smaller : ∀ u : List Junction, drawingSize u < drawingSize w → CompatibleDrawingOrders u) :
    HasLowerOrderBetweenTerminalCeilings first x h := by
  classical
  have whole := drawn ▸ checked
  let bound := (abscissas middle).toFinset.sup id
  have bounds (r : Run) (rm : r ∈ middle) (a : Nat) (am : a ∈ r.points) : a ≤ bound :=
    Finset.le_sup (f := id) (List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨r, rm, am⟩))
  have path := (RunConnections.of_check whole).tail.prefix
  have conditions := middle_run_conditions whole upper
  let normalized := orientRight middle bound
  let v := word normalized
  have valid : check normalized = true := check_orientRight bounds path conditions someRun
  have read : w = [Junction.east] ++ v ++ [Junction.west] := by
    rw [← word_drawWord_of_order order, drawn, word_of_two_higher_ends someRun left right upper,
      show v = word middle from word_orientRight middle bound]
  have length : w.length = 1 + v.length + 1 := by simp [read, Nat.add_comm]
  have size : drawingSize v < drawingSize w := by
    simp only [drawingSize, read, List.length_append, List.length_singleton, List.countP_append,
      List.countP_cons, Junction.switchWalls, Bool.false_eq_true, ↓reduceIte, List.countP_nil, Nat.add_zero]
    omega
  let interval : JunctionInterval w.length v.length := ⟨1, by omega⟩
  have letters : interval.letters w.get = v.get := by
    funext k
    have position : (interval.junction k).val = 1 + k.val := rfl
    simp only [JunctionInterval.letters, Function.comp_apply, List.get_eq_getElem]
    rw [List.getElem_of_eq read, List.getElem_append_left (show (interval.junction k).val < ([Junction.east] ++ v).length by
      simp only [position, List.length_append, List.length_singleton]
      exact Nat.add_lt_add_left k.isLt _), List.getElem_append_right (by simp [position])]
    simp only [position, List.length_singleton, Nat.add_sub_cancel_left]
  obtain ⟨xs, hs, ord, inj, stations, drawing⟩ := exists_indexed_drawing_of_check valid
  obtain ⟨rank, nested⟩ := smaller v size xs hs ord inj (fun {_ _} => stations) (drawing.symm ▸ valid)
    (tunnelPhase first w.get (interval.gap 0))
  let adjusted : TunnelWallOrder (tunnelPhase first w.get (interval.gap 0)) (interval.letters w.get) :=
    cast (congrArg (TunnelWallOrder (tunnelPhase first w.get (interval.gap 0))) letters.symm) rank
  obtain ⟨base, coords⟩ := interval.exists_partial_wall_order adjusted
  have keep : interval.columns = (Finset.univ.erase 0).erase (Fin.last w.length) := by
    ext p
    rw [JunctionInterval.mem_columns_iff_bounds]
    simp only [Finset.mem_erase, Finset.mem_univ, and_true]
    change (1 ≤ p.val ∧ p.val ≤ 1 + v.length) ↔ p ≠ Fin.last w.length ∧ p ≠ 0
    simp only [ne_eq, ← Fin.val_inj, Fin.val_last, Fin.val_zero]
    have := p.isLt
    omega
  suffices pair : ∃ base : PartialWallOrder first w.get interval.columns,
      ∀ p ∈ interval.columns, ∀ q ∈ interval.columns, h (gapRun w p) < h (gapRun w q) → GapOverlap x p q →
        InsideTunnel (coordinateInterval base.coord p) (coordinateInterval base.coord q) by
    rwa [keep] at pair
  obtain ⟨e, levels, overlaps, _, traversal⟩ :=
    exists_orientRight_equiv bounds path conditions someRun
  have inNormalized (p : Gap v) : p.val < (all normalized).length := by
    rw [all_length (fun eq => by simp [eq, check, simpleCenterline] at valid)]
    exact p.isLt
  have inMiddle (p : Gap v) : p.val < (all middle).length :=
    orientRight_length middle bound ▸ inNormalized p
  let seg (p : Gap v) : Segment middle := (all middle)[p.val]'(inMiddle p)
  have atNew (p : Gap v) : cast (congrArg Segment drawing) (gapSegment ord inj p) = e (seg p) := by
    rw [CeilingCut.cast_gapSegment_eq_ofColumn ord inj valid drawing]
    exact (traversal p.val (inMiddle p) (inNormalized p)).symm
  have atOld (p : Gap v) :
      cast (congrArg Segment drawn) (gapSegment order injective (interval.gap p)) =
        ((seg p).ofPrefix (post := [trail])).ofTail (r := lead) := by
    rw [CeilingCut.cast_gapSegment_eq_ofColumn order injective whole drawn]
    apply (ofColumn_of_middle whole left (inMiddle p) _ ?_).symm
    exact rfl
  have castHeight {a b : List Run} (eq : a = b) (s : Segment a) :
      (cast (congrArg Segment eq) s).height = s.height := by cases eq; rfl
  have castOverlap {a b : List Run} (eq : a = b) (s t : Segment a) :
      (cast (congrArg Segment eq) s).Overlaps (cast (congrArg Segment eq) t) ↔ s.Overlaps t := by
    cases eq
    rfl
  have heights (p : Gap v) : hs (gapRun v p) = h (gapRun w (interval.gap p)) := by
    calc
      hs (gapRun v p) = (gapSegment ord inj p).height := (gapSegment_height ord inj p).symm
      _ = (e (seg p)).height := (castHeight drawing _).symm.trans (congrArg Segment.height (atNew p))
      _ = (seg p).height := levels _
      _ = (gapSegment order injective (interval.gap p)).height :=
        (congrArg Segment.height (atOld p)).symm.trans (castHeight drawn _)
      _ = h (gapRun w (interval.gap p)) := gapSegment_height order injective _
  have commonOverlap (p q : Gap v) :
      GapOverlap x (interval.gap p) (interval.gap q) → GapOverlap xs p q := by
    change (gapSegment order injective (interval.gap p)).Overlaps (gapSegment order injective (interval.gap q)) →
      (gapSegment ord inj p).Overlaps (gapSegment ord inj q)
    rw [← castOverlap drawn, atOld, atOld, ← castOverlap drawing, atNew, atNew, overlaps]
    exact id
  refine ⟨base, ?_⟩
  intro a am b bm low ov
  obtain ⟨p, rfl⟩ := interval.mem_columns.mp am
  obtain ⟨q, rfl⟩ := interval.mem_columns.mp bm
  have inside := nested p q (by rwa [heights, heights]) (commonOverlap p q ov)
  have castRanks {a b : Fin v.length → Junction} (eq : a = b)
      (layout : TunnelWallOrder (tunnelPhase first w.get (interval.gap 0)) a) :
      (cast (congrArg (TunnelWallOrder (tunnelPhase first w.get (interval.gap 0))) eq) layout).wallRank =
        layout.wallRank := by cases eq; rfl
  have sameRanks : adjusted.wallRank = rank.wallRank := castRanks letters.symm rank
  change base.coord (interval.wall (false, q)) < base.coord (interval.wall (false, p)) ∧
    base.coord (interval.wall (true, p)) < base.coord (interval.wall (true, q))
  simpa only [coords, sameRanks, wallInterval, InsideTunnel] using inside

private def gapHeights (runs : List Run) : List Nat :=
  runs.flatMap fun r => List.replicate (r.marks.length + 1) r.height

private theorem gapHeights_drawWord {w : List Junction} {x : WordPoint w → Nat} {h : RunIndex w → Nat}
    (order : WordDrawingOrder x h) :
    gapHeights (drawWord x h) = (List.finRange (w.length + 1)).map (h ∘ gapRun w) := by
  have data := congrArg (List.map (Prod.fst : Nat × Nat × Nat → Nat)) (drawWord_traversalData order)
  rw [List.map_flatMap, List.map_map] at data
  change _ = (List.finRange (w.length + 1)).map (h ∘ gapRun w) at data
  rw [← data]
  unfold gapHeights
  congr 1
  funext r
  simp [List.map_map, Function.comp_def, List.length_zip, Run.points]

/-- If the last two gap heights differ, the final run is unmarked
and removing it deletes exactly the last height in the ledger. -/
private theorem gapHeights_unsnoc_of_distinct {runs : List Run} {earlier : List Nat} {a b : Nat}
    (ledger : gapHeights runs = earlier ++ [a,b]) (different : a ≠ b) :
    ∃ (pre : List Run) (last : Run), runs = pre ++ [last] ∧ last.marks = [] ∧ last.height = b ∧
      gapHeights pre = earlier ++ [a] := by
  have nonempty : runs ≠ [] := by
    intro eq
    simp [eq, gapHeights] at ledger
  let pre := runs.dropLast
  let last := runs.getLast nonempty
  have split : runs = pre ++ [last] := (List.dropLast_append_getLast nonempty).symm
  have data : gapHeights pre ++ List.replicate (last.marks.length + 1) last.height = earlier ++ [a,b] := by
    rw [split] at ledger
    simpa only [gapHeights, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil] using ledger
  have count : (gapHeights pre).length + (last.marks.length + 1) = earlier.length + 2 := by
    simpa only [List.length_append, List.length_replicate, List.length_cons, List.length_nil] using congrArg List.length data
  have limit {i : Nat} (lo : (gapHeights pre).length ≤ i) (hi : i < earlier.length + 2) :
      (earlier ++ [a,b])[i]? = some last.height := by
    rw [← data, List.getElem?_append_right lo]
    have bound : i - (gapHeights pre).length < last.marks.length + 1 := by omega
    simp only [List.getElem?_replicate, ite_eq_left bound]
  have atB := limit (i := earlier.length + 1) (by omega) (by omega)
  rw [List.getElem?_append_right (by omega), show earlier.length + 1 - earlier.length = 1 by omega] at atB
  change some b = some last.height at atB
  have lastHeight := (Option.some.inj atB).symm
  have empty : last.marks = [] := by
    by_contra marked
    have positive := List.length_pos_iff.mpr marked
    have atA := limit (i := earlier.length) (by omega) (by omega)
    rw [List.getElem?_append_right (by rfl), Nat.sub_self] at atA
    change some a = some last.height at atA
    exact different ((Option.some.inj atA).trans lastHeight)
  refine ⟨pre,last,split,empty,lastHeight, List.append_cancel_right (bs := [b]) ?_⟩
  simpa only [empty, List.length_nil, List.replicate_succ, List.replicate_zero,
    lastHeight, List.append_assoc, List.singleton_append] using data

/-- Read three consecutive high end runs from their distinct adjacent levels. -/
theorem three_final_runs_above {w : List Junction} {x : WordPoint w → Nat} {h : RunIndex w → Nat}
    (order : WordDrawingOrder x h) (long : 2 < w.length)
    {g p : Gap w} (roofAt : g.val + 2 = w.length) (troughAt : p.val + 1 = w.length)
    {floor : Nat} (floorLe : floor ≤ h (gapRun w g))
    (firstPair : h (gapRun w g) ≠ h (gapRun w p))
    (secondPair : h (gapRun w p) ≠ h (gapRun w (Fin.last w.length)))
    (below : ∀ i : Gap w, i.val < g.val → h (gapRun w i) < floor) :
    ∃ (pre : List Run) (roof trough tip : Run),
      drawWord x h = pre ++ [roof,trough,tip] ∧ pre ≠ [] ∧
      roof.marks = [] ∧ trough.marks = [] ∧ tip.marks = [] ∧
      h (gapRun w g) = roof.height ∧ h (gapRun w p) = trough.height ∧
      h (gapRun w (Fin.last w.length)) = tip.height ∧
      ∀ s ∈ pre, s.height < floor := by
  let q := Fin.last w.length
  let before : Gap w := ⟨w.length - 3, by omega⟩
  let H := h ∘ gapRun w
  let columns := (List.finRange (w.length + 1)).map H
  let earlier := columns.take before.val
  have count : columns.length = w.length + 1 := by simp [columns]
  have atColumn (i : Gap w) : columns[i.val]? = some (H i) := by
    have atIndex : (List.finRange (w.length + 1))[i.val]? = some i := by
      rw [List.getElem?_eq_getElem (by simpa using i.isLt)]
      exact congrArg some (Fin.ext (by simp))
    rw [show columns = _ from rfl, List.getElem?_map, atIndex, Option.map_some]
  have atDrop (i : Gap w) (k : Nat) (atK : i.val = before.val + k) :
      (columns.drop before.val)[k]? = some (H i) := by
    rw [List.getElem?_drop, ← atK, atColumn]
  have lastFour : columns.drop before.val = [H before, H g, H p, H q] := by
    apply List.ext_getElem
    · simp only [List.length_drop, count, List.length_cons, List.length_nil]
      change w.length + 1 - (w.length - 3) = 4
      omega
    intro i hi hj
    have lt : i < 4 := by simpa using hj
    have idx : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    have get (s : Gap w) (eq : s.val = before.val + i) : (columns.drop before.val)[i] = H s :=
      Option.some.inj ((List.getElem?_eq_getElem hi).symm.trans (atDrop s i eq))
    rcases idx with rfl | rfl | rfl | rfl
    · exact get before (by omega)
    · exact get g (by change g.val = w.length - 3 + 1; omega)
    · exact get p (by change p.val = w.length - 3 + 2; omega)
    · exact get q (by change w.length = w.length - 3 + 3; omega)
  have data : gapHeights (drawWord x h) = earlier ++ [H before,H g,H p,H q] := by
    rw [gapHeights_drawWord order, ← lastFour]
    exact (List.take_append_drop before.val columns).symm
  have beforeLow : H before < H g :=
    (below before (by change w.length - 3 < g.val; omega)).trans_le floorLe
  obtain ⟨uv,tip,final,tipEmpty,tipLevel,dataTip⟩ := gapHeights_unsnoc_of_distinct
    (earlier := earlier ++ [H before,H g]) (a := H p) (b := H q)
    (by simpa only [List.append_assoc, List.cons_append, List.nil_append] using data) secondPair
  obtain ⟨u,trough,behind,troughEmpty,troughLevel,dataTrough⟩ := gapHeights_unsnoc_of_distinct
    (earlier := earlier ++ [H before]) (a := H g) (b := H p)
    (by simpa only [List.append_assoc, List.cons_append, List.nil_append] using dataTip) firstPair
  obtain ⟨pre,roof,front,roofEmpty,roofLevel,dataPre⟩ :=
    gapHeights_unsnoc_of_distinct (a := H before) (b := H g) (by simpa only [List.append_assoc, List.cons_append, List.nil_append] using dataTrough) beforeLow.ne
  have nonempty : pre ≠ [] := by
    intro eq
    simp [eq, gapHeights] at dataPre
  have draw : drawWord x h = pre ++ [roof,trough,tip] := by
    rw [final, behind, front]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
  refine ⟨pre,roof,trough,tip,draw,nonempty,roofEmpty,troughEmpty,tipEmpty,
    roofLevel.symm,troughLevel.symm,tipLevel.symm,?_⟩
  intro s sm
  have mem : s.height ∈ gapHeights pre := List.mem_flatMap.mpr ⟨s,sm,by simp⟩
  obtain ⟨i, hi, atI⟩ := List.mem_iff_getElem.mp mem
  have width : (gapHeights pre).length = before.val + 1 := by
    rw [dataPre, List.length_append, List.length_singleton]
    have le : before.val ≤ columns.length := by rw [count]; exact before.isLt.le
    simp [earlier, List.length_take, min_eq_left le]
  let k : Gap w := ⟨i, by have := before.isLt; omega⟩
  have atHeight := atColumn k
  have fromPre : columns = gapHeights pre ++ [H g,H p,H q] := by
    rw [dataPre, List.append_assoc, List.singleton_append]
    exact (gapHeights_drawWord order).symm.trans data
  rw [fromPre, List.getElem?_append_left hi, List.getElem?_eq_getElem hi, atI] at atHeight
  rw [Option.some.inj atHeight]
  exact below k (by change i < g.val; change (gapHeights pre).length = w.length - 3 + 1 at width; omega)

/-- Read three consecutive unmarked high gaps at the end of a drawing. -/
theorem three_higher_final_runs {w : List Junction} {x : WordPoint w → Nat} {h : RunIndex w → Nat}
    (order : WordDrawingOrder x h) (long : 2 < w.length)
    {g p : Gap w} (roofAt : g.val + 2 = w.length) (troughAt : p.val + 1 = w.length)
    (mid : h (gapRun w p) < h (gapRun w (Fin.last w.length)))
    (high : h (gapRun w (Fin.last w.length)) < h (gapRun w g))
    (below : ∀ i : Gap w, i.val < g.val → h (gapRun w i) < h (gapRun w p)) :
    ∃ (pre : List Run) (roof trough tip : Run),
      drawWord x h = pre ++ [roof,trough,tip] ∧ pre ≠ [] ∧
      roof.marks = [] ∧ trough.marks = [] ∧ tip.marks = [] ∧
      h (gapRun w g) = roof.height ∧ h (gapRun w p) = trough.height ∧
      h (gapRun w (Fin.last w.length)) = tip.height ∧
      trough.height < tip.height ∧ tip.height < roof.height ∧
      ∀ s ∈ pre, s.height < trough.height := by
  obtain ⟨pre, roof, trough, tip, drawn, nonempty, rb, tb, eb, hr, ht, he, old⟩ :=
    three_final_runs_above order long roofAt troughAt (mid.trans high).le
      (mid.trans high).ne.symm mid.ne below
  exact ⟨pre, roof, trough, tip, drawn, nonempty, rb, tb, eb, hr, ht, he,
    by rwa [← ht, ← he], by rwa [← he, ← hr], fun s sm => ht ▸ old s sm⟩

/-- The final two indexed gaps are distinct high runs, both unmarked,
when the preceding gaps are all lower. -/
theorem two_higher_final_runs {w : List Junction} {x : WordPoint w → Nat} {h : RunIndex w → Nat}
    (order : WordDrawingOrder x h) (checked : check (drawWord x h) = true) (long : 1 < w.length)
    {g : Gap w} (penultimate : g.val + 1 = w.length)
    (low : h (gapRun w (Fin.last w.length)) < h (gapRun w g))
    (below : ∀ p : Gap w, p ≠ g → p ≠ Fin.last w.length → h (gapRun w p) < h (gapRun w (Fin.last w.length))) :
    ∃ (pre : List Run) (roof tip : Run), drawWord x h = pre ++ [roof, tip] ∧ pre ≠ [] ∧
      roof.marks = [] ∧ tip.marks = [] ∧
      h (gapRun w g) = roof.height ∧ h (gapRun w (Fin.last w.length)) = tip.height ∧
      tip.height < roof.height ∧ ∀ s ∈ pre, s.height < tip.height := by
  let runs := drawWord x h
  let q := Fin.last w.length
  let columns := (List.finRange (w.length + 1)).map (h ∘ gapRun w)
  have atColumn (p : Gap w) : columns[p.val]? = some (h (gapRun w p)) := by
    have inList : p.val < (List.finRange (w.length + 1)).length := by simpa using p.isLt
    have get : (List.finRange (w.length + 1))[p.val] = p := Fin.ext (by simp)
    rw [show columns = _ from rfl, List.getElem?_map, List.getElem?_eq_getElem inList, get]
    rfl
  have data : gapHeights runs = columns := gapHeights_drawWord order
  have runNonempty : runs ≠ [] := fun eq => by simp [show drawWord x h = [] from eq, check, simpleCenterline] at checked
  let front := runs.dropLast
  let tip := runs.getLast runNonempty
  have split : runs = front ++ [tip] := (List.dropLast_append_getLast runNonempty).symm
  have dataTip : gapHeights front ++ List.replicate (tip.marks.length+1) tip.height = columns := by
    rw [split] at data
    simpa only [gapHeights, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil] using data
  have count : (gapHeights front).length + (tip.marks.length + 1) = w.length + 1 := by
    simpa only [columns, List.length_append, List.length_map, List.length_replicate,
      List.length_finRange] using congrArg List.length dataTip
  have suffixTip (p : Gap w) (before : (gapHeights front).length ≤ p.val) :
      h (gapRun w p) = tip.height := by
    have atP := atColumn p
    rw [← dataTip, List.getElem?_append_right before] at atP
    have bound : p.val - (gapHeights front).length < tip.marks.length + 1 := by
      have := p.isLt
      omega
    simpa only [List.getElem?_replicate, ite_eq_left bound, Option.some.injEq] using atP.symm
  have tipHeight : h (gapRun w q) = tip.height := suffixTip q (by change _ ≤ w.length; omega)
  have tipEmpty : tip.marks = [] := by
    by_contra nonempty
    have pos := List.length_pos_iff.mpr nonempty
    have eq := suffixTip g (by omega)
    exact low.ne (tipHeight.trans eq.symm)
  have frontLength : (gapHeights front).length = w.length := by
    rw [tipEmpty, List.length_nil] at count
    omega
  have frontNonempty : front ≠ [] := by
    intro eq
    rw [eq] at frontLength
    simp [gapHeights] at frontLength
    omega
  let pre := front.dropLast
  let roof := front.getLast frontNonempty
  have splitFront : front = pre ++ [roof] := (List.dropLast_append_getLast frontNonempty).symm
  have draw : drawWord x h = pre ++ [roof,tip] := by
    simpa only [splitFront, List.append_assoc, List.singleton_append] using split
  have dataRoof : (gapHeights pre ++ List.replicate (roof.marks.length+1) roof.height) ++ [tip.height] = columns := by
    rw [splitFront, tipEmpty] at dataTip
    simpa only [gapHeights, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.length_nil, List.replicate_succ, List.replicate_zero] using dataTip
  have roofLength : (gapHeights pre).length + (roof.marks.length + 1) = w.length := by
    rw [splitFront] at frontLength
    simpa only [gapHeights, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.length_append, List.length_replicate] using frontLength
  have suffixRoof (p : Gap w) (left : (gapHeights pre).length ≤ p.val) (right : p.val < w.length) :
      h (gapRun w p) = roof.height := by
    have atP := atColumn p
    rw [← dataRoof, List.getElem?_append_left (by simpa [roofLength] using right),
      List.getElem?_append_right left] at atP
    have bound : p.val - (gapHeights pre).length < roof.marks.length + 1 := by omega
    simpa only [List.getElem?_replicate, ite_eq_left bound, Option.some.injEq] using atP.symm
  have roofHeight : h (gapRun w g) = roof.height := suffixRoof g (by omega) (by omega)
  have roofEmpty : roof.marks = [] := by
    by_contra nonempty
    have pos := List.length_pos_iff.mpr nonempty
    let p : Gap w := ⟨w.length - 2, by omega⟩
    have pRead : p.val = w.length - 2 := rfl
    have pg : p ≠ g := fun eq => by have := congrArg Fin.val eq; omega
    have pq : p ≠ q := fun eq => by have := congrArg Fin.val eq; change p.val = w.length at this; omega
    have same := suffixRoof p (by omega) (by omega)
    exact ((below p pg pq).trans low).ne (same.trans roofHeight.symm)
  have preLength : (gapHeights pre).length + 1 = w.length := by
    simpa only [roofEmpty, List.length_nil, Nat.zero_add] using roofLength
  have preNonempty : pre ≠ [] := by
    intro eq
    rw [eq] at preLength
    simp [gapHeights] at preLength
    omega
  refine ⟨pre,roof,tip,draw,preNonempty,roofEmpty,tipEmpty,roofHeight,tipHeight,tipHeight ▸ roofHeight ▸ low, ?_⟩
  intro r mem
  have appears : r.height ∈ gapHeights pre :=
    List.mem_flatMap.mpr ⟨r,mem,by simp⟩
  obtain ⟨i, hi, hiValue⟩ := List.mem_iff_getElem.mp appears
  let p : Gap w := ⟨i, by omega⟩
  have atP := atColumn p
  rw [← dataRoof, List.append_assoc, List.getElem?_append_left hi,
    List.getElem?_eq_getElem hi, hiValue] at atP
  have eq := Option.some.inj atP
  have pg : p ≠ g := fun eq => by have val := congrArg Fin.val eq; change i = g.val at val; omega
  have pq : p ≠ q := fun eq => by have val := congrArg Fin.val eq; change i = w.length at val; omega
  rw [eq, ← tipHeight]
  exact below p pg pq

private theorem terminal_runs_unmarked
    {w : List Junction} {x : WordPoint w → Nat} {h : RunIndex w → Nat}
    (order : WordDrawingOrder x h) (long : 1 < w.length)
    (below : ∀ p : Gap w, p ≠ 0 → p ≠ Fin.last w.length →
      h (gapRun w p) < h (gapRun w 0) ∧ h (gapRun w p) < h (gapRun w (Fin.last w.length)))
    {lead trail : Run} {middle : List Run} (drawn : drawWord x h = lead :: middle ++ [trail]) :
    lead.marks = [] ∧ trail.marks = [] ∧
      ∀ s ∈ middle, s.height < lead.height ∧ s.height < trail.height := by
  let enumerated := (List.finRange (w.length + 1)).map (h ∘ gapRun w)
  have data : List.replicate (lead.marks.length + 1) lead.height ++ gapHeights middle ++
      List.replicate (trail.marks.length + 1) trail.height = enumerated := by
    simpa [drawn, gapHeights, List.flatMap_append, List.append_assoc] using gapHeights_drawWord order
  have atColumn (p : Gap w) : enumerated[p.val]? = some (h (gapRun w p)) := by
    have bound : p.val < (List.finRange (w.length + 1)).length := by simpa using p.isLt
    have atP : (List.finRange (w.length + 1))[p.val] = p := Fin.ext (by simp)
    simp only [enumerated]
    rw [List.getElem?_map, List.getElem?_eq_getElem bound, atP]
    rfl
  have len : 1 + lead.marks.length + (gapHeights middle).length + (trail.marks.length + 1) =
      w.length + 1 := by
    have eq := congrArg List.length data
    simp only [List.length_append, List.length_replicate, enumerated, List.length_map, List.length_finRange] at eq
    omega
  have heightLead : lead.height = h (gapRun w 0) := by
    have eq := atColumn (0 : Gap w)
    rw [← data] at eq
    simpa [List.replicate_succ] using eq
  have heightTrail : trail.height = h (gapRun w (Fin.last w.length)) := by
    have eq := atColumn (Fin.last w.length)
    have pos : (Fin.last w.length).val =
        (List.replicate (lead.marks.length + 1) lead.height ++ gapHeights middle).length +
          trail.marks.length := by simp; omega
    rw [← data, pos, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left] at eq
    simpa using eq
  have leadEmpty : lead.marks = [] := by
    by_contra nonempty
    let p : Gap w := ⟨1, by omega⟩
    have strict := (below p (by intro bad; have := congrArg Fin.val bad; simp [p] at this)
      (by intro bad; have := congrArg Fin.val bad; simp [p] at this; omega)).1
    have eq := atColumn p
    have pBound : p.val < (List.replicate (lead.marks.length + 1) lead.height).length := by
      have positive := List.length_pos_iff.mpr nonempty
      simp [p, positive]
    rw [← data, List.append_assoc, List.getElem?_append_left pBound] at eq
    have ht : lead.height = h (gapRun w p) := by simpa [p, List.length_pos_iff.mpr nonempty] using eq
    exact strict.ne (ht.symm.trans heightLead)
  have trailEmpty : trail.marks = [] := by
    by_contra nonempty
    let p : Gap w := ⟨w.length - 1, by omega⟩
    have strict := (below p (by intro bad; have := congrArg Fin.val bad; simp [p] at this; omega)
      (by intro bad; have := congrArg Fin.val bad; simp [p] at this; omega)).2
    have eq := atColumn p
    have positive := List.length_pos_iff.mpr nonempty
    have pos : p.val = (List.replicate (lead.marks.length + 1) lead.height ++ gapHeights middle).length +
        (trail.marks.length - 1) := by simp [p]; omega
    rw [← data, pos, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left] at eq
    have ht : trail.height = h (gapRun w p) := by simpa [show trail.marks.length - 1 < trail.marks.length + 1 by omega] using eq
    exact strict.ne (ht.symm.trans heightTrail)
  refine ⟨leadEmpty, trailEmpty, ?_⟩
  intro s sm
  have ht : s.height ∈ gapHeights middle :=
    List.mem_flatMap.mpr ⟨s, sm, by simp⟩
  obtain ⟨i, index, atI⟩ := List.mem_iff_getElem.mp ht
  have length : (gapHeights middle).length + 1 = w.length := by
    simp only [leadEmpty, trailEmpty, List.length_nil] at len
    omega
  let p : Gap w := ⟨1 + i, by omega⟩
  have recorded : enumerated[p.val]? = some s.height := by
    rw [← data, leadEmpty, List.length_nil, List.replicate_succ, List.replicate_zero,
      List.singleton_append, List.cons_append]
    change (lead.height :: (gapHeights middle ++ List.replicate (trail.marks.length + 1) trail.height))[1+i]? = _
    rw [Nat.add_comm 1 i, List.getElem?_cons_succ, List.getElem?_append_left index,
      List.getElem?_eq_getElem index, atI]
  have eq := Option.some.inj (recorded.symm.trans (atColumn p))
  have low := below p (fun bad => by have := congrArg Fin.val bad; simp [p] at this)
    (fun bad => by have := congrArg Fin.val bad; simp [p] at this; omega)
  simpa only [← eq, heightLead, heightTrail] using low

/-- If the two endpoint gaps are higher than every interior gap,
induction supplies a wall order on all interior gaps. -/
theorem exists_lower_order_between_terminal_ceilings {w : List Junction} {first : Bool}
    {x : WordPoint w → Nat} {h : RunIndex w → Nat}
    (order : WordDrawingOrder x h) (injective : Function.Injective h)
    (checked : check (drawWord x h) = true) (long : 1 < w.length)
    (below : ∀ p : Gap w, p ≠ 0 → p ≠ Fin.last w.length →
      h (gapRun w p) < h (gapRun w 0) ∧ h (gapRun w p) < h (gapRun w (Fin.last w.length)))
    (smaller : ∀ u : List Junction, drawingSize u < drawingSize w → CompatibleDrawingOrders u) :
    HasLowerOrderBetweenTerminalCeilings first x h := by
  obtain ⟨lead, tail, starts⟩ := List.exists_cons_of_ne_nil (l := drawWord x h)
    (fun empty => by simp [empty, check, simpleCenterline] at checked)
  have tailNonempty : tail ≠ [] := by
    intro empty
    subst tail
    let p : Gap w := ⟨1, by omega⟩
    have atLead (a : Gap w) : (gapSegment order injective a).run = lead :=
      List.mem_singleton.mp (starts ▸ (gapSegment order injective a).runMem)
    have same := congrArg Run.height ((atLead p).trans (atLead 0).symm)
    rw [gapSegment_height order injective, gapSegment_height order injective] at same
    exact (below p (by intro eq; have := congrArg Fin.val eq; simp [p] at this)
      (by intro eq; have := congrArg Fin.val eq; simp [p] at this; omega)).1.ne same
  let middle := tail.dropLast
  let trail := tail.getLast tailNonempty
  have drawn : drawWord x h = lead :: middle ++ [trail] := by
    rw [starts, ← List.dropLast_append_getLast tailNonempty]
    rfl
  obtain ⟨left, right, upper⟩ := terminal_runs_unmarked order long below drawn
  have nonempty : middle ≠ [] := by
    intro empty
    have read : word [lead, trail] = w := by
      simpa [drawn, empty] using word_drawWord_of_order order
    have one := congrArg List.length read
    simp [RayDiagram.word, left, right] at one
    omega
  exact exists_lower_order_between_higher_terminal_runs order injective checked drawn nonempty left right upper smaller

end MapFolding.ComponentAssembly
