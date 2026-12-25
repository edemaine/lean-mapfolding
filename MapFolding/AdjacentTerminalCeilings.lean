import MapFolding.TerminalTurn
import MapFolding.TerminalWindow
import MapFolding.SeparatorInduction
import MapFolding.FinalCeilingOrders
import MapFolding.RunHeightRedraw

/-! Consecutive high runs at an endpoint can be reduced to a spanning cap.
The shorter drawing preserves the nesting constraints on the retained gaps. -/

namespace MapFolding.ComponentAssembly

open GluingCandidate RayDiagram RayDiagram.Segment RayFaceAccounting StackAssembly

/-- The indexed prefix of a checked drawing has the same endpoints and
heights on each retained segment. -/
private theorem indexed_prefix_geometry
    {w v : List Junction} {x : WordPoint w → Nat} {h : RunIndex w → Nat}
    {xs : WordPoint v → Nat} {hs : RunIndex v → Nat}
    (order : WordDrawingOrder x h) (inj : Function.Injective h)
    (ord : WordDrawingOrder xs hs) (inj' : Function.Injective hs)
    {pre post : List Run} (valid : check (pre ++ post) = true) (prefixValid : check pre = true)
    (drawn : drawWord x h = pre ++ post) (prefixDrawn : drawWord xs hs = pre)
    (p : Gap v) (q : Gap w) (atSame : p.val = q.val) :
    hs (gapRun v p) = h (gapRun w q) ∧
      xs (gapLeft v p) = x (gapLeft w q) ∧ xs (gapRight v p) = x (gapRight w q) ∧
      xs p.castSucc = x q.castSucc ∧ xs p.succ = x q.succ := by
  let s := cast (congrArg Segment prefixDrawn) (gapSegment ord inj' p)
  let t := cast (congrArg Segment drawn) (gapSegment order inj q)
  have eq : s.ofPrefix = t := by
    dsimp only [s, t]
    rw [CeilingCut.cast_gapSegment_eq_ofColumn ord inj' prefixValid prefixDrawn,
      CeilingCut.cast_gapSegment_eq_ofColumn order inj valid drawn]
    exact Segment.ofColumn_ofPrefix prefixValid valid _ _ atSame
  let data {runs : List Run} (s : Segment runs) := (s.height, s.left, s.right, s.traversalEndpoints)
  have castData {rs ts : List Run} (eq : rs = ts) (s : Segment rs) :
      data (cast (congrArg Segment eq) s) = data s := by cases eq; rfl
  have same := congrArg (fun s : Segment (pre ++ post) => data s) eq
  change data s = data t at same
  dsimp only [s, t] at same
  rw [castData prefixDrawn, castData drawn] at same
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simpa only [data, Segment.height, gapSegment_height] using congrArg Prod.fst same
  · exact congrArg (fun a => a.2.1) same
  · exact congrArg (fun a => a.2.2.1) same
  · simpa only [data, gapSegment_traversalEndpoints ord inj' (prefixDrawn.symm ▸ prefixValid),
      gapSegment_traversalEndpoints order inj (drawn.symm ▸ valid)] using congrArg (fun a => a.2.2.2.1) same
  · simpa only [data, gapSegment_traversalEndpoints ord inj' (prefixDrawn.symm ▸ prefixValid),
      gapSegment_traversalEndpoints order inj (drawn.symm ▸ valid)] using congrArg (fun a => a.2.2.2.2) same

/-- An unmarked terminal run gives the height and both endpoints of its indexed gap. -/
private theorem terminal_run_data {w : List Junction} {x : WordPoint w → Nat} {h : RunIndex w → Nat}
    (order : WordDrawingOrder x h) {pre tail : List Run} (drawn : drawWord x h = pre ++ tail)
    (unmarked : ∀ r ∈ tail, r.marks = []) (j : Fin tail.length) (a : Gap w)
    (column : a.val + tail.length = w.length + 1 + j.val) :
    tail[j].height = h (gapRun w a) ∧
      tail[j].left = x (gapLeft w a) ∧ tail[j].right = x (gapRight w a) := by
  let data (runs : List Run) := runs.flatMap fun r => (r.points.zip r.points.tail).map (r.height, ·)
  let entry (r : Run) := (r.height, r.start, r.finish)
  have tailData (rs : List Run) (blank : ∀ r ∈ rs, r.marks = []) : data rs = rs.map entry := by
    induction rs with
    | nil => rfl
    | cons r rs ih =>
      have empty := blank r List.mem_cons_self
      have sub := ih (fun r rm => blank r (List.mem_cons_of_mem _ rm))
      change ((r.points.zip r.points.tail).map (r.height, ·)) ++ data rs = entry r :: rs.map entry
      rw [sub]
      simp [Run.points, empty, entry]
  have ledger : data pre ++ tail.map entry =
      (List.finRange (w.length + 1)).map (fun i : Gap w => (h (gapRun w i), x i.castSucc, x i.succ)) := by
    rw [← tailData tail unmarked, ← List.flatMap_append, ← drawn, drawWord_traversalData order]
  have count := congrArg List.length ledger
  simp only [List.length_append, List.length_map, List.length_finRange] at count
  have found := congrArg (fun us : List (Nat × Nat × Nat) => us[a.val]?) ledger
  have atA : (List.finRange (w.length + 1))[a.val]? = some a := by
    rw [List.getElem?_eq_getElem (by simpa using a.isLt)]
    exact congrArg some (Fin.ext (by simp))
  rw [List.getElem?_map, atA, Option.map_some, List.getElem?_append_right (by omega),
    show a.val - (data pre).length = j.val by omega, List.getElem?_map, List.getElem?_eq_getElem j.isLt,
    Option.map_some] at found
  have datum := Option.some.inj found
  refine ⟨congrArg Prod.fst datum, ?_⟩
  have same := congrArg Prod.snd datum
  have left : tail[j].start = x a.castSucc := congrArg Prod.fst same
  have right : tail[j].finish = x a.succ := congrArg Prod.snd same
  have ordered := order.gaps a
  cases dir : goingRight w a.val <;>
    simp only [gapLeft, gapRight, dir, Bool.false_eq_true, ite_false, ite_true] at ordered ⊢
  · simp only [Run.left, Run.right, left, right, min_eq_right ordered.le, max_eq_left ordered.le, and_self]
  · simp only [Run.left, Run.right, left, right, min_eq_left ordered.le, max_eq_right ordered.le, and_self]

private theorem terminal_run_ends {w : List Junction} {x : WordPoint w → Nat} {h : RunIndex w → Nat}
    (order : WordDrawingOrder x h) {pre tail : List Run} (drawn : drawWord x h = pre ++ tail)
    (unmarked : ∀ r ∈ tail, r.marks = []) (j : Fin tail.length) (a : Gap w)
    (column : a.val + tail.length = w.length + 1 + j.val) :
    tail[j].left = x (gapLeft w a) ∧ tail[j].right = x (gapRight w a) :=
  (terminal_run_data order drawn unmarked j a column).2

private theorem repaired_roof_bounds {pre : List Run} {roof cap : Run}
    (repaired : repairFinish pre roof = pre.map (Run.reindex Nat.succ id) ++ [cap]) :
    if roof.forward then
      cap.left = roof.start + 1 ∧ ∀ r ∈ pre, r.right + 1 < cap.right
    else cap.right = roof.start + 1 ∧ ∀ r ∈ pre, cap.left < r.left + 1 := by
  let lower := pre.map (Run.reindex Nat.succ id)
  let shifted := roof.reindex Nat.succ id
  have dir : shifted.forward = roof.forward := by simp [shifted, Run.reindex, Run.forward]
  let finish := if shifted.forward then (shifted.finish :: lower.map Run.right).max!.succ else 0
  have eq : shifted.withFinish finish = cap := by
    change lower ++ [shifted.withFinish finish] = lower ++ [cap] at repaired
    exact List.mem_singleton.mp ((List.append_cancel_left repaired) ▸ List.mem_singleton_self _)
  rw [← eq]
  cases forward : roof.forward
  · have zero : finish = 0 := by simp [finish, dir, forward]
    simp [zero, shifted, Run.withFinish, Run.reindex, Run.left, Run.right]
  · have maxBound (y : Nat) (mem : y ∈ shifted.finish :: lower.map Run.right) : y < finish := by
      simp only [finish, dir, forward, ite_true]
      exact Nat.lt_succ_of_le ((List.max?_eq_some_iff.mp (List.max?_eq_some_max (by simp))).2 y mem)
    have past := maxBound shifted.finish List.mem_cons_self
    have start : shifted.start < shifted.finish := of_decide_eq_true (dir.trans forward)
    have order := (start.trans past).le
    simp only [ite_true, Run.left, Run.right, Run.withFinish,
      min_eq_left order, max_eq_right order]
    constructor
    · rfl
    · intro r mem
      change r.right + 1 < finish
      have atEnd : (r.reindex Nat.succ id).right = r.right + 1 := by
        simp [Run.right, Run.reindex, max_add_add_right]
      rw [← atEnd]
      exact maxBound _ (List.mem_cons_of_mem _ (List.mem_map_of_mem (List.mem_map_of_mem mem)))

private theorem roof_contact_of_span {w : List Junction} {x : WordPoint w → Nat}
    {roof : Run} {a b : Gap w}
    (span : roof.left ≤ x (gapLeft w b) ∧ x (gapRight w b) ≤ roof.right)
    (overlap : GapOverlap x a b) :
    if roof.forward then roof.start < x (gapRight w a) else x (gapLeft w a) < roof.start := by
  cases dir : roof.forward
  · have order : roof.finish ≤ roof.start := Nat.le_of_not_gt (of_decide_eq_false dir)
    simpa only [dir, Bool.false_eq_true, ite_false, Run.right, max_eq_left order] using
      overlap.1.trans_le span.2
  · have order : roof.start ≤ roof.finish := (of_decide_eq_true dir : roof.start < roof.finish).le
    simpa only [dir, ite_true, Run.left, min_eq_left order] using span.1.trans_lt overlap.2

/-- The extended final roof orders the retained prefix and covers every
retained gap that touched one of the original high gaps. -/
private theorem exists_terminal_roof_order {w : List Junction}
    {x : WordPoint w → Nat} {h : RunIndex w → Nat}
    (order : WordDrawingOrder x h) (inj : Function.Injective h)
    (checked : check (drawWord x h) = true)
    {pre tail : List Run} {roof : Run}
    (drawn : drawWord x h = (pre ++ [roof]) ++ tail)
    (nonempty : pre ≠ []) (roofEmpty : roof.marks = [])
    (upper : ∀ s ∈ pre, s.height < roof.height ∧ ∀ r ∈ tail, s.height < r.height)
    (contacts : ∀ a b : Gap w, a.val < (word pre).length + 1 → (word pre).length + 1 ≤ b.val →
      GapOverlap x a b →
      if roof.forward then roof.start < x (gapRight w a) else x (gapLeft w a) < roof.start)
    (smaller : ∀ v : List Junction, drawingSize v < drawingSize w → CompatibleDrawingOrders v)
    (size : drawingSize (word pre ++ [Junction.west]) < drawingSize w)
    (first : Bool)
    (embed : Gap (word pre ++ [Junction.west]) → Gap w) (index : ∀ i, (embed i).val = i.val) :
    let short := word pre ++ [Junction.west]
    let last := Fin.last short.length
    ∃ base : TunnelWallOrder first short.get,
      (∀ a b : Gap short, a ≠ last → b ≠ last →
        h (gapRun w (embed a)) < h (gapRun w (embed b)) →
        GapOverlap x (embed a) (embed b) →
        InsideTunnel (wallInterval base.wallRank a) (wallInterval base.wallRank b)) ∧
      (∀ a : Gap short, a ≠ last → ∀ b : Gap w, short.length ≤ b.val →
        GapOverlap x (embed a) b →
        InsideTunnel (wallInterval base.wallRank a) (wallInterval base.wallRank last)) ∧
      ∀ a : Gap short, a ≠ last → h (gapRun w (embed a)) < roof.height ∧
        ∀ r ∈ tail, h (gapRun w (embed a)) < r.height := by
  let v := word pre
  let short := v ++ [Junction.west]
  let last := Fin.last short.length
  have valid := drawn ▸ checked
  have valid' : check (pre ++ ([roof] ++ tail)) = true := by
    rwa [← List.append_assoc]
  have prefixDrawnFull : drawWord x h = pre ++ ([roof] ++ tail) := by rwa [← List.append_assoc]
  have prefixValid : check pre = true := check_prefix_of_no_lower_overlap valid' nonempty (by
    intro a am b bm lower
    rcases List.mem_cons.mp bm with rfl | bm
    · exact (upper a am).1.not_gt lower |>.elim
    · exact ((upper a am).2 b bm).not_gt lower |>.elim)
  have preRoof : word (pre ++ [roof]) = short := by
    have atEnd := word_snoc_unmarked pre.dropLast (pre.getLast nonempty) roof roofEmpty
    rwa [List.dropLast_append_getLast nonempty,
      ite_eq_right (upper _ (List.getLast_mem nonempty)).1.not_gt] at atEnd
  let baseRuns := pre.map (Run.reindex Nat.succ id)
  obtain ⟨cap, repaired, capHeight, capMarks, _, _⟩ :=
    repairFinish_extends (pre := pre) (roof := roof)
  have shortValid : check (baseRuns ++ [cap]) = true :=
    repaired ▸ check_repairFinish_of_higher_suffix valid roofEmpty
      (fun r mem => (upper r mem).1.le) (fun r mem s sm => ((upper r mem).2 s sm).le)
  have shortRead : word (baseRuns ++ [cap]) = short := by
    rw [← repaired, word_repairFinish, preRoof]
  have len : short.length = v.length + 1 := by simp [short]
  let into (p : Gap v) : Gap short := ⟨p.val, by rw [len]; omega⟩
  have lower (p : Gap short) (notRoof : p ≠ last) : ∃ i, into i = p := by
    have lt := p.isLt
    have n : p.val ≠ short.length := fun eq => notRoof (Fin.ext eq)
    exact ⟨⟨p.val, by omega⟩, Fin.ext rfl⟩
  obtain ⟨xs, hs, ord, inj', _, prefixDrawn⟩ := exists_indexed_drawing_of_check prefixValid
  obtain ⟨ys, ks, ord', inj'', station, newDrawn⟩ := exists_indexed_drawing_of_check shortValid
  generalize readShort : word (baseRuns ++ [cap]) = t at ys ks ord' inj'' station newDrawn
  rw [shortRead] at readShort
  subst t
  have scaleOrder : CoordinateOrder pre Nat.succ id := ⟨fun _ _ => Nat.succ_lt_succ_iff, fun _ _ => Iff.rfl⟩
  have scaled : drawWord (Nat.succ ∘ xs) hs = baseRuns := by
    have eq := drawWord_reindex xs hs Nat.succ id
    simpa only [Function.id_comp, prefixDrawn, baseRuns] using eq
  have scaledOrd : WordDrawingOrder (Nat.succ ∘ xs) hs :=
    ⟨fun p => Nat.succ_lt_succ (ord.gaps p), ord.east, ord.west⟩
  have scaledValid : check baseRuns = true := scaleOrder.check_reindex.trans prefixValid
  have geom (p : Gap v) :
      ks (gapRun short (into p)) = h (gapRun w (embed (into p))) ∧
      ys (gapLeft short (into p)) = x (gapLeft w (embed (into p))) + 1 ∧
      ys (gapRight short (into p)) = x (gapRight w (embed (into p))) + 1 := by
    have a := indexed_prefix_geometry order inj ord inj' valid' prefixValid prefixDrawnFull prefixDrawn p (embed (into p)) (index (into p)).symm
    have b := indexed_prefix_geometry ord' inj'' scaledOrd inj' shortValid scaledValid newDrawn scaled p (into p) rfl
    exact ⟨b.1.symm.trans a.1, b.2.1.symm.trans (congrArg Nat.succ a.2.1),
      b.2.2.1.symm.trans (congrArg Nat.succ a.2.2.1)⟩
  have belowSuffix (p : Gap v) : h (gapRun w (embed (into p))) < roof.height ∧
      ∀ r ∈ tail, h (gapRun w (embed (into p))) < r.height := by
    obtain ⟨r, mem, level, _, _⟩ := drawWord_run_of_gap_of_order ord.gaps inj' p
    have old := indexed_prefix_geometry order inj ord inj' valid' prefixValid prefixDrawnFull prefixDrawn p (embed (into p)) (index (into p)).symm
    rw [← old.1, ← level]
    exact upper _ (prefixDrawn ▸ mem)
  have capGeom : ks (gapRun short last) = cap.height ∧
      ys (gapLeft short last) = cap.left ∧ ys (gapRight short last) = cap.right := by
    let lastRaw := last.cast (congrArg (· + 1) (congrArg List.length shortRead.symm))
    let root := Segment.ofColumn shortValid lastRaw
    have capIdx : lastRaw.val = (word baseRuns).length + 1 := by
      have readScaled : word baseRuns = v := scaled ▸ word_drawWord_of_order scaledOrd
      simp [lastRaw, last, shortRead, readScaled, len]
    have rootRun : root.run = cap :=
      (Segment.ofColumn_first_of_final_run (by simp [baseRuns,nonempty]) shortValid lastRaw capIdx).1
    have unmarked : cap.marks = [] := by simp [capMarks,roofEmpty]
    have one : cap.segments = [(cap.left,cap.right)] := by
      simp only [Run.segments, Run.forward, Run.points, unmarked, List.map_nil,
        Run.left, Run.right, Nat.min_def, Nat.max_def]
      split <;> rename_i dir <;> simp at dir ⊢ <;> omega
    have rootMem := root.segmentMem
    rw [rootRun, one] at rootMem
    have coords := List.mem_singleton.mp rootMem
    have casted := CeilingCut.cast_gapSegment_eq_ofColumn ord' inj'' shortValid newDrawn last
    change cast (congrArg Segment newDrawn) (gapSegment ord' inj'' last) = root at casted
    have carry {rs ts : List Run} (eq : rs = ts) (s : Segment rs) :
        let t := cast (congrArg Segment eq) s
        (t.height, t.left, t.right) = (s.height, s.left, s.right) := by cases eq; rfl
    have data := carry newDrawn (gapSegment ord' inj'' last)
    rw [casted] at data
    exact ⟨(gapSegment_height ord' inj'' last).symm.trans ((congrArg Prod.fst data).symm.trans
        (congrArg Run.height rootRun)),
      (congrArg (fun a => a.2.1) data).symm.trans (congrArg Prod.fst coords),
      (congrArg (fun a => a.2.2) data).symm.trans (congrArg Prod.snd coords)⟩
  obtain ⟨base, nested⟩ := smaller short size ys ks ord' inj'' (fun {_ _} => station)
    (newDrawn.symm ▸ shortValid) first
  refine ⟨base, ?_, ?_, ?_⟩
  · intro a b oldA oldB lt ov
    obtain ⟨p, rfl⟩ := lower a oldA
    obtain ⟨q, rfl⟩ := lower b oldB
    apply nested _ _ (by rwa [(geom p).1,(geom q).1])
    unfold GapOverlap
    rw [(geom p).2.1, (geom p).2.2, (geom q).2.1, (geom q).2.2]
    exact ⟨Nat.succ_lt_succ ov.1, Nat.succ_lt_succ ov.2⟩
  · intro a oldA b late ov
    obtain ⟨p, rfl⟩ := lower a oldA
    apply nested _ _ (by rw [(geom p).1, capGeom.1, capHeight]; exact (belowSuffix p).1)
    have near := contacts (embed (into p)) b (by rw [index]; exact p.isLt) (by simpa using late) ov
    unfold GapOverlap
    rw [(geom p).2.1, (geom p).2.2, capGeom.2.1, capGeom.2.2]
    obtain ⟨r, mem, _, lo, hi⟩ := drawWord_run_of_gap_of_order ord.gaps inj' p
    have range := Horizontal.gap_in_run_span_of_gaps ord.gaps p
    have source := indexed_prefix_geometry order inj ord inj' valid' prefixValid prefixDrawnFull prefixDrawn
      p (embed (into p)) (index (into p)).symm
    rw [← lo, ← hi, source.2.1, source.2.2.1] at range
    have width := (order.gaps (embed (into p))).le
    have bounds := repaired_roof_bounds repaired
    cases direction : roof.forward
    · simp only [direction, Bool.false_eq_true, ite_false] at bounds near
      exact ⟨bounds.1 ▸ Nat.succ_lt_succ near,
        (bounds.2 r (prefixDrawn ▸ mem)).trans_le (Nat.succ_le_succ (range.1.trans width))⟩
    · simp only [direction, ite_true] at bounds near
      exact ⟨(Nat.succ_le_succ (width.trans range.2)).trans_lt (bounds.2 r (prefixDrawn ▸ mem)),
        bounds.1 ▸ Nat.succ_lt_succ near⟩
  · intro a oldA
    obtain ⟨p, rfl⟩ := lower a oldA
    exact belowSuffix p

/-- Replace the two top runs by their extended roof. The terminal east
turn can then restore the lower run using the roof's interior slots. -/
private theorem exists_layout_of_two_higher_final_runs {w : List Junction} {g : Gap w}
    {x : WordPoint w → Nat} {h : RunIndex w → Nat}
    (order : WordDrawingOrder x h) (inj : Function.Injective h)
    (checked : check (drawWord x h) = true)
    {pre : List Run} {roof tip : Run}
    (drawn : drawWord x h = pre ++ [roof, tip]) (nonempty : pre ≠ [])
    (roofEmpty : roof.marks = []) (tipEmpty : tip.marks = [])
    (before : g.val + 1 = w.length)
    (heightG : h (gapRun w g) = roof.height) (heightQ : h (gapRun w (Fin.last w.length)) = tip.height)
    (low : tip.height < roof.height) (upper : ∀ r ∈ pre, r.height < tip.height)
    (below : ∀ p : Gap w, p ≠ g → p ≠ Fin.last w.length → h (gapRun w p) < tip.height)
    (smaller : ∀ v : List Junction, drawingSize v < drawingSize w → CompatibleDrawingOrders v)
    (first : Bool) :
    ∃ layout : TunnelWallOrder first w.get, RespectsTunnelNesting layout x h := by
  let short := word pre ++ [Junction.west]
  let q := Fin.last w.length
  let last := Fin.last short.length
  have valid := drawn ▸ checked
  have preRoof : word (pre ++ [roof]) = short := by
    have atEnd := word_snoc_unmarked pre.dropLast (pre.getLast nonempty) roof roofEmpty
    rwa [List.dropLast_append_getLast nonempty,
      ite_eq_right ((upper _ (List.getLast_mem nonempty)).trans low).not_gt] at atEnd
  have fullRead : w = short ++ [Junction.east] := by
    have atEnd := word_snoc_unmarked pre roof tip tipEmpty
    rw [ite_eq_left low, preRoof] at atEnd
    exact (word_drawWord_of_order order).symm.trans ((congrArg word drawn).trans (by
      simpa only [List.append_assoc, List.singleton_append] using atEnd))
  have len : short.length + 1 = w.length := by simp [fullRead]
  have gCol : g.val = short.length := by omega
  have shortSize : drawingSize short < drawingSize w := by
    rw [fullRead]
    simp [drawingSize, Junction.switchWalls]
  let embed (i : Gap short) : Gap w := i.castSucc.cast (congrArg (· + 1) len)
  have atRoof : embed last = g := Fin.ext gCol.symm
  have earlier (a : Gap w) (lt : a.val < g.val) : ∃ i : Gap short, embed i = a ∧ i ≠ last := by
    let i : Gap short := ⟨a.val, by omega⟩
    exact ⟨i, Fin.ext rfl, fun eq => lt.ne ((congrArg Fin.val eq).trans gCol.symm)⟩
  have late (a : Gap w) (bound : g.val ≤ a.val) : a = g ∨ a = q := by
    have le := a.isLt
    have atColumn : a.val = g.val ∨ a.val = q.val := by
      change _ ∨ a.val = w.length
      omega
    exact atColumn.imp Fin.ext Fin.ext
  have empty : ∀ r ∈ [roof,tip], r.marks = [] := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro s (rfl | rfl)
    · exact roofEmpty
    · exact tipEmpty
  have gEnds : roof.left = x (gapLeft w g) ∧ roof.right = x (gapRight w g) :=
    terminal_run_ends order drawn empty ⟨0, by simp⟩ g (by simp; omega)
  have qEnds : tip.left = x (gapLeft w q) ∧ tip.right = x (gapRight w q) :=
    terminal_run_ends order drawn empty ⟨1, by simp⟩ q (by simp [q])
  have qInG := final_run_span_within_of_between_heights valid nonempty upper low
  have span (a : Gap w) (bound : (word pre).length + 1 ≤ a.val) :
      roof.left ≤ x (gapLeft w a) ∧ x (gapRight w a) ≤ roof.right := by
    have bound' : short.length ≤ a.val := by simpa [short] using bound
    rcases late a (by omega) with eq | eq
    · rw [eq, ← gEnds.1, ← gEnds.2]
      exact ⟨le_rfl, le_rfl⟩
    · rwa [eq, ← qEnds.1, ← qEnds.2]
  obtain ⟨base, prefixNest, capNest, _⟩ := exists_terminal_roof_order order inj checked
    (by simpa only [List.append_assoc, List.singleton_append] using drawn)
    nonempty roofEmpty (fun r mem => ⟨(upper r mem).trans low, by simpa using upper r mem⟩)
    (fun _ b _ late overlap => roof_contact_of_span (span b late) overlap)
    smaller shortSize first embed (fun _ => rfl)
  have labels (i : Fin short.length) : w.get (i.castSucc.cast len) = short.get i := by
    change w[i.val] = short[i.val]
    rw [List.getElem_of_eq fullRead, List.getElem_append_left i.isLt]
  have east : w.get ((Fin.last short.length).cast len) = .east := by
    change w[short.length] = .east
    simp [List.getElem_of_eq fullRead, List.getElem_append_right]
  have extend {m : Nat} (tags : Fin m → Junction) (len : short.length + 1 = m)
      (prefixWord : ∀ i : Fin short.length, tags (i.castSucc.cast len) = short.get i)
      (east : tags ((Fin.last short.length).cast len) = .east) :
      let i (p : Gap short) : Fin (m + 1) := p.castSucc.cast (congrArg (· + 1) len)
      ∃ layout : TunnelWallOrder first tags,
        (∀ a b : Wall short.length, layout.wallRank (a.1, i a.2) < layout.wallRank (b.1, i b.2) ↔
          base.wallRank a < base.wallRank b) ∧
        (∀ p ≠ last, InsideTunnel (wallInterval base.wallRank p) (wallInterval base.wallRank last) →
          InsideTunnel (wallInterval layout.wallRank (i p)) (wallInterval layout.wallRank (Fin.last m))) ∧
        InsideTunnel (wallInterval layout.wallRank (Fin.last m)) (wallInterval layout.wallRank (i last)) := by
    subst m
    simp only [Fin.cast_eq_self] at prefixWord east ⊢
    have same : tags ∘ Fin.castSucc = short.get := funext prefixWord
    let earlier : TunnelWallOrder first (tags ∘ Fin.castSucc) :=
      cast (congrArg (TunnelWallOrder first) same.symm) base
    have castRanks {a b : Fin short.length → Junction} (eq : a = b)
        (layout : TunnelWallOrder first a) :
        (cast (congrArg (TunnelWallOrder first) eq) layout).wallRank = layout.wallRank := by
      cases eq
      rfl
    have ranks : earlier.wallRank = base.wallRank := castRanks same.symm base
    obtain ⟨layout, cmp, preserved⟩ := earlier.exists_layout_after_terminal_turn true east
    have step := layout.step (Fin.last short.length)
    rw [east] at step
    exact ⟨layout, by simpa only [ranks] using cmp,
      fun p ne inside => (preserved p ne).mpr (by simpa only [ranks] using inside), step⟩
  obtain ⟨layout, comparison, insideTip, tipInside⟩ := extend w.get len labels east
  refine ⟨layout, fun a b ab ov => ?_⟩
  have fromPrefix (i : Gap short) (early : i ≠ last) :
      h (gapRun w (embed i)) < tip.height := by
    have neRoof : embed i ≠ g := by
      rw [← atRoof]
      exact fun eq => early (Fin.ext (congrArg (fun j : Gap w => j.val) eq))
    have neTip : embed i ≠ q := by
      intro eq
      have atLast := congrArg Fin.val eq
      have := i.isLt
      change i.val = w.length at atLast
      omega
    exact below _ neRoof neTip
  have preserves (i j : Gap short)
      (under : InsideTunnel (wallInterval base.wallRank i) (wallInterval base.wallRank j)) :
      InsideTunnel (wallInterval layout.wallRank (embed i)) (wallInterval layout.wallRank (embed j)) :=
    ⟨(comparison (false,j) (false,i)).mpr under.1, (comparison (true,i) (true,j)).mpr under.2⟩
  by_cases aLow : a.val < g.val
  · obtain ⟨i, rfl, early⟩ := earlier a aLow
    by_cases bLow : b.val < g.val
    · obtain ⟨j, rfl, earlyJ⟩ := earlier b bLow
      exact preserves i j (prefixNest i j early earlyJ ab ov)
    have bLate : g.val ≤ b.val := by omega
    have under := capNest i early b (by change short.length ≤ b.val; omega) ov
    rcases late b bLate with eq | eq
    · rw [eq, ← atRoof]
      exact preserves i last under
    · exact eq.symm ▸ insideTip i early under
  have bLate : g.val ≤ b.val := by
    by_contra! early
    obtain ⟨i, rfl, earlyI⟩ := earlier b early
    have level := fromPrefix i earlyI
    rcases late a (Nat.le_of_not_gt aLow) with rfl | rfl
    · exact (level.trans low).not_gt (by rwa [heightG] at ab)
    · exact level.not_gt (by rwa [heightQ] at ab)
  rcases late a (Nat.le_of_not_gt aLow) with rfl | rfl <;> rcases late b bLate with eq | eq <;> subst b
  · exact (Nat.lt_irrefl _ ab).elim
  · exact (low.not_gt (by rwa [heightG, heightQ] at ab)).elim
  · exact atRoof ▸ tipInside
  · exact (Nat.lt_irrefl _ ab).elim

/-- The highest gap and the next highest gap occupy consecutive
columns at one endpoint. -/
def AdjacentHighestCeilings {w : List Junction} (g q : Gap w) : Prop :=
  (g.val + 1 = w.length ∧ q = Fin.last w.length) ∨ (g.val = 1 ∧ q = 0)

/-- The adjacent pair at either endpoint can be replaced by one
spanning cap while the smaller drawing is ordered. -/
theorem AdjacentHighestCeilings.exists_layout {w : List Junction}
    {x : WordPoint w → Nat} {h : RunIndex w → Nat} {g q : Gap w}
    (shape : AdjacentHighestCeilings g q)
    (order : WordDrawingOrder x h) (inj : Function.Injective h)
    (checked : check (drawWord x h) = true) (long : 1 < w.length)
    (low : h (gapRun w q) < h (gapRun w g))
    (below : ∀ p : Gap w, p ≠ g → p ≠ q → h (gapRun w p) < h (gapRun w q))
    (smaller : ∀ u : List Junction, drawingSize u < drawingSize w → CompatibleDrawingOrders u)
    (first : Bool) :
    ∃ layout : TunnelWallOrder first w.get, RespectsTunnelNesting layout x h := by
  have finalCase {v : List Junction} {xs : WordPoint v → Nat} {hs : RunIndex v → Nat}
      {g : Gap v} (ord : WordDrawingOrder xs hs) (inj' : Function.Injective hs)
      (valid : check (drawWord xs hs) = true) (long : 1 < v.length) (before : g.val + 1 = v.length)
      (low : hs (gapRun v (Fin.last v.length)) < hs (gapRun v g))
      (below : ∀ p : Gap v, p ≠ g → p ≠ Fin.last v.length → hs (gapRun v p) < hs (gapRun v (Fin.last v.length)))
      (fits : drawingSize v = drawingSize w) :
      ∃ layout : TunnelWallOrder first v.get, RespectsTunnelNesting layout xs hs := by
    obtain ⟨pre,roof,tip,drawn,nonempty,roofEmpty,tipEmpty,heightG,heightQ,lower,upper⟩ :=
      two_higher_final_runs ord valid long before low below
    exact exists_layout_of_two_higher_final_runs ord inj' valid drawn nonempty roofEmpty tipEmpty
      before heightG heightQ lower upper (fun i ig iq => heightQ ▸ below i ig iq)
      (fun v small => smaller v (small.trans_eq fits)) first
  rcases shape with ⟨before, rfl⟩ | ⟨one, rfl⟩
  · exact finalCase order inj checked long before low below rfl
  obtain ⟨head, tail, drawn⟩ := List.exists_cons_of_ne_nil (l := drawWord x h)
    (fun eq => by simp [eq, check, simpleCenterline] at checked)
  obtain ⟨pre, last, bound, mirror, xs, hs, ord, inj', e, points, valid, _, read, _, index, pointData, gapData⟩ :=
    exists_indexed_reversal_geometry order inj checked drawn
  let v := word (pre ++ [last])
  have length : v.length = w.length := (congrArg List.length read).trans (reverseWord_length w)
  have terminal : e 0 = Fin.last v.length := Fin.ext (by rw [index]; simp [length])
  have before : (e g).val + 1 = v.length := by rw [index, one, length]; omega
  have levels (p : Gap w) : hs (gapRun v (e p)) = h (gapRun w p) := by
    simpa only [Segment.height, gapSegment_height] using (gapData p).1
  have size : drawingSize v = drawingSize w := by
    rw [show v = reverseWord w from read]
    simp [drawingSize, reverseWord, List.countP_map, Function.comp_def]
  obtain ⟨layout, nested⟩ := finalCase ord inj' valid (length.symm ▸ long) before
    (by rwa [← terminal, levels, levels]) (by
      intro p notRoof notEnd
      obtain ⟨p, rfl⟩ := e.surjective p
      rw [← terminal, levels, levels]
      exact below p (fun eq => notRoof (congrArg e eq)) (fun eq => notEnd (eq ▸ terminal))) size
  have overlaps := (reversed_gap_span_parity g e points bound mirror pointData gapData).2.2.2.2
  exact exists_layout_of_reversed_nesting read e index levels (fun a b => (overlaps a b).1.mpr)
    layout nested first

private theorem exists_layout_of_three_higher_final_runs {w : List Junction}
    {x : WordPoint w → Nat} {h : RunIndex w → Nat} {g p : Gap w}
    (order : WordDrawingOrder x h) (inj : Function.Injective h)
    (checked : check (drawWord x h) = true) (long : 2 < w.length)
    (roofAt : g.val + 2 = w.length) (troughAt : p.val + 1 = w.length)
    (mid : h (gapRun w p) < h (gapRun w (Fin.last w.length)))
    (high : h (gapRun w (Fin.last w.length)) < h (gapRun w g))
    (below : ∀ i : Gap w, i.val < g.val → h (gapRun w i) < h (gapRun w p))
    (smaller : ∀ v : List Junction, drawingSize v < drawingSize w → CompatibleDrawingOrders v)
    (first : Bool) : ∃ layout : TunnelWallOrder first w.get, RespectsTunnelNesting layout x h := by
  obtain ⟨pre,roof,trough,tip,drawn,nonempty,roofEmpty,troughEmpty,tipEmpty,
    _,_,_,midRaw,highRaw,upper⟩ := three_higher_final_runs order long roofAt troughAt mid high below
  let short := word pre ++ [Junction.west]
  let last := Fin.last short.length
  let q := Fin.last w.length
  have preRoof : word (pre ++ [roof]) = short := by
    have atEnd := word_snoc_unmarked pre.dropLast (pre.getLast nonempty) roof roofEmpty
    rwa [List.dropLast_append_getLast nonempty,
      ite_eq_right ((upper _ (List.getLast_mem nonempty)).trans (midRaw.trans highRaw)).not_gt] at atEnd
  have preTrough : word (pre ++ [roof,trough]) = short ++ [Junction.east] := by
    have atEnd := word_snoc_unmarked pre roof trough troughEmpty
    rw [ite_eq_left (midRaw.trans highRaw), preRoof] at atEnd
    simpa only [List.append_assoc, List.cons_append, List.nil_append] using atEnd
  have read : w = short ++ [Junction.east,Junction.west] := by
    have atEnd := word_snoc_unmarked (pre ++ [roof]) trough tip tipEmpty
    rw [ite_eq_right midRaw.not_gt] at atEnd
    have full : word (pre ++ [roof,trough,tip]) = word (pre ++ [roof,trough]) ++ [Junction.west] := by
      simpa only [List.append_assoc, List.cons_append, List.nil_append] using atEnd
    rw [preTrough, List.append_assoc, List.singleton_append] at full
    exact (word_drawWord_of_order order).symm.trans ((congrArg word drawn).trans full)
  have len : short.length + 2 = w.length := by simp [read]
  have gCol : g.val = short.length := by omega
  have pCol : p.val = short.length + 1 := by omega
  have size : drawingSize short < drawingSize w := by
    rw [read]
    simp [drawingSize, Junction.switchWalls]
  let embed (i : Gap short) : Gap w := i.castSucc.castSucc.cast (congrArg (· + 1) len)
  have atRoof : embed last = g := Fin.ext gCol.symm
  have earlier (a : Gap w) (lt : a.val < g.val) : ∃ i : Gap short, embed i = a ∧ i ≠ last := by
    let i : Gap short := ⟨a.val, by omega⟩
    exact ⟨i, Fin.ext rfl, fun eq => lt.ne ((congrArg Fin.val eq).trans gCol.symm)⟩
  have empty : ∀ r ∈ [roof,trough,tip], r.marks = [] := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro s (rfl | rfl | rfl)
    · exact roofEmpty
    · exact troughEmpty
    · exact tipEmpty
  have roofEnds : roof.left = x (gapLeft w g) ∧ roof.right = x (gapRight w g) :=
    terminal_run_ends order drawn empty ⟨0, by simp⟩ g (by simp; omega)
  have troughEnds : trough.left = x (gapLeft w p) ∧ trough.right = x (gapRight w p) :=
    terminal_run_ends order drawn empty ⟨1, by simp⟩ p (by simp; omega)
  have tipEnds : tip.left = x (gapLeft w q) ∧ tip.right = x (gapRight w q) :=
    terminal_run_ends order drawn empty ⟨2, by simp⟩ q (by simp [q])
  have valid := drawn ▸ checked
  have ⟨troughIn, tipIn⟩ := final_pair_spans_within valid nonempty upper midRaw highRaw
  have late (a : Gap w) (bound : short.length ≤ a.val) : a = g ∨ a = p ∨ a = q := by
    have le := a.isLt
    have atColumn : a.val = g.val ∨ a.val = p.val ∨ a.val = q.val := by
      change _ ∨ _ ∨ a.val = w.length
      omega
    exact atColumn.imp Fin.ext (fun h => h.imp Fin.ext Fin.ext)
  have span (a : Gap w) (bound : (word pre).length + 1 ≤ a.val) :
      roof.left ≤ x (gapLeft w a) ∧ x (gapRight w a) ≤ roof.right := by
    rcases late a (by simpa [short] using bound) with eq | eq | eq
    · rw [eq, ← roofEnds.1, ← roofEnds.2]
      exact ⟨le_rfl, le_rfl⟩
    · rwa [eq, ← troughEnds.1, ← troughEnds.2]
    · rwa [eq, ← tipEnds.1, ← tipEnds.2]
  obtain ⟨base, prefixNest, capNest, _⟩ := exists_terminal_roof_order order inj checked
    (by simpa only [List.append_assoc, List.singleton_append] using drawn)
    nonempty roofEmpty (fun r mem => ⟨(upper r mem).trans (midRaw.trans highRaw), by
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro s (rfl | rfl)
      · exact upper r mem
      · exact (upper r mem).trans midRaw⟩)
    (fun _ b _ late overlap => roof_contact_of_span (span b late) overlap)
    smaller size first embed (fun _ => rfl)
  have labels (i : Fin short.length) : w.get (i.castSucc.castSucc.cast len) = short.get i := by
    change w[i.val] = short[i.val]
    rw [List.getElem_of_eq read, List.getElem_append_left i.isLt]
  have east : w.get ((Fin.last short.length).castSucc.cast len) = .east := by
    change w[short.length] = .east
    simp [List.getElem_of_eq read, List.getElem_append_right]
  have west : w.get ((Fin.last (short.length + 1)).cast len) = .west := by
    change w[short.length + 1] = .west
    simp [List.getElem_of_eq read, List.getElem_append_right]
  have extend {n : Nat} (tags : Fin n → Junction) (len : short.length + 2 = n)
      (prefixWord : ∀ i : Fin short.length, tags (i.castSucc.castSucc.cast len) = short.get i)
      (east : tags ((Fin.last short.length).castSucc.cast len) = .east)
      (west : tags ((Fin.last (short.length + 1)).cast len) = .west) :
      let e (i : Gap short) : Fin (n + 1) := i.castSucc.castSucc.cast (congrArg (· + 1) len)
      let p := (Fin.last (short.length + 1)).castSucc.cast (congrArg (· + 1) len)
      let q := Fin.last n
      ∃ layout : TunnelWallOrder first tags,
        (∀ i j : Gap short, InsideTunnel (wallInterval base.wallRank i) (wallInterval base.wallRank j) →
          InsideTunnel (wallInterval layout.wallRank (e i)) (wallInterval layout.wallRank (e j))) ∧
        InsideTunnel (wallInterval layout.wallRank p) (wallInterval layout.wallRank q) ∧
        InsideTunnel (wallInterval layout.wallRank q) (wallInterval layout.wallRank (e last)) ∧
        ∀ i : Gap short, i ≠ last →
          InsideTunnel (wallInterval base.wallRank i) (wallInterval base.wallRank last) →
          InsideTunnel (wallInterval layout.wallRank (e i)) (wallInterval layout.wallRank p) ∧
          InsideTunnel (wallInterval layout.wallRank (e i)) (wallInterval layout.wallRank q) := by
    subst n
    simp only [Fin.cast_eq_self] at prefixWord east west ⊢
    have same : tags ∘ Fin.castSucc ∘ Fin.castSucc = short.get := funext prefixWord
    let lower : TunnelWallOrder first (tags ∘ Fin.castSucc ∘ Fin.castSucc) :=
      cast (congrArg (TunnelWallOrder first) same.symm) base
    have castRanks {a b : Fin short.length → Junction} (eq : a = b)
        (layout : TunnelWallOrder first a) :
        (cast (congrArg (TunnelWallOrder first) eq) layout).wallRank = layout.wallRank := by
      cases eq
      rfl
    have ranks : lower.wallRank = base.wallRank := castRanks same.symm base
    obtain ⟨layout, cmp, troughIn, tipIn, contains⟩ := lower.exists_layout_after_terminal_east_west east west
    rw [ranks] at cmp contains
    refine ⟨layout, fun i j under => ⟨(cmp (false,j) (false,i)).mpr under.1,
      (cmp (true,i) (true,j)).mpr under.2⟩, troughIn, tipIn, contains⟩
  obtain ⟨layout, preserves, troughInTip, tipInRoof, contains⟩ := extend w.get len labels east west
  have atTrough : (Fin.last (short.length + 1)).castSucc.cast (congrArg (· + 1) len) = p :=
    Fin.ext pCol.symm
  rw [atTrough] at troughInTip contains
  change InsideTunnel (wallInterval layout.wallRank q) (wallInterval layout.wallRank (embed last)) at tipInRoof
  rw [atRoof] at tipInRoof
  have qCol : q.val = w.length := rfl
  have compose {a b c : Nat × Nat} (ab : InsideTunnel a b) (bc : InsideTunnel b c) : InsideTunnel a c :=
    ⟨bc.1.trans ab.1, ab.2.trans bc.2⟩
  refine ⟨layout, fun a b ab ov => ?_⟩
  by_cases aLow : a.val < g.val
  · obtain ⟨i, rfl, iLower⟩ := earlier a aLow
    by_cases bLow : b.val < g.val
    · obtain ⟨j, rfl, jLower⟩ := earlier b bLow
      exact preserves i j (prefixNest i j iLower jLower ab ov)
    have bLate : short.length ≤ b.val := by omega
    have under := capNest i iLower b bLate ov
    rcases late b bLate with rfl | rfl | rfl
    · rw [← atRoof]
      exact preserves i last under
    · exact (contains i iLower under).1
    · exact (contains i iLower under).2
  have aLate : short.length ≤ a.val := by omega
  have bLate : short.length ≤ b.val := by
    by_contra! early
    have belowP := below b (by omega)
    rcases late a aLate with rfl | rfl | rfl
    · exact ((belowP.trans (mid.trans high)).not_gt ab)
    · exact belowP.not_gt ab
    · exact (belowP.trans mid).not_gt ab
  rcases late a aLate with rfl | rfl | rfl <;>
    rcases late b bLate with rfl | rfl | rfl
  · exact (Nat.lt_irrefl _ ab).elim
  · exact ((mid.trans high).not_gt ab).elim
  · exact (high.not_gt ab).elim
  · exact compose troughInTip tipInRoof
  · exact (Nat.lt_irrefl _ ab).elim
  · exact troughInTip
  · exact tipInRoof
  · exact (mid.not_gt ab).elim
  · exact (Nat.lt_irrefl _ ab).elim

/-- In one traversal direction, the final three gaps are the three
highest, with the largest first and the smallest in the middle. -/
def TerminalTripleCeiling {w : List Junction} (h : RunIndex w → Nat) (g q : Gap w) : Prop :=
  ∃ p : Gap w,
    ((g.val + 2 = w.length ∧ p.val + 1 = w.length ∧ q = Fin.last w.length) ∨
      (g.val = 2 ∧ p.val = 1 ∧ q = 0)) ∧
    h (gapRun w p) < h (gapRun w q) ∧
    ∀ i : Gap w, i ≠ g → i ≠ q → i ≠ p → h (gapRun w i) < h (gapRun w p)

/-- The highest of three terminal runs can be extended into an exposed
cap. The two discarded runs can then be restored inside the cap. -/
theorem TerminalTripleCeiling.exists_layout {w : List Junction} {x : WordPoint w → Nat}
    {h : RunIndex w → Nat} {g q : Gap w}
    (shape : TerminalTripleCeiling h g q)
    (order : WordDrawingOrder x h) (inj : Function.Injective h)
    (checked : check (drawWord x h) = true) (long : 2 < w.length)
    (high : h (gapRun w q) < h (gapRun w g))
    (smaller : ∀ v : List Junction, drawingSize v < drawingSize w → CompatibleDrawingOrders v)
    (first : Bool) : ∃ layout : TunnelWallOrder first w.get, RespectsTunnelNesting layout x h := by
  obtain ⟨p, placement, mid, below⟩ := shape
  have finalCase {v : List Junction} {xs : WordPoint v → Nat} {hs : RunIndex v → Nat}
      {g p : Gap v} (ord : WordDrawingOrder xs hs) (inj' : Function.Injective hs)
      (valid : check (drawWord xs hs) = true) (long : 2 < v.length)
      (roofAt : g.val + 2 = v.length) (troughAt : p.val + 1 = v.length)
      (mid : hs (gapRun v p) < hs (gapRun v (Fin.last v.length)))
      (high : hs (gapRun v (Fin.last v.length)) < hs (gapRun v g))
      (below : ∀ i : Gap v, i ≠ g → i ≠ Fin.last v.length → i ≠ p → hs (gapRun v i) < hs (gapRun v p))
      (size : drawingSize v = drawingSize w) :
      ∃ layout : TunnelWallOrder first v.get, RespectsTunnelNesting layout xs hs := by
    refine exists_layout_of_three_higher_final_runs ord inj' valid long roofAt troughAt mid high
      (fun i lt => below i ?_ ?_ ?_) (fun v lt => smaller v (lt.trans_eq size)) first
    · exact (Nat.ne_of_lt lt) ∘ congrArg Fin.val
    · intro eq
      rw [eq] at lt
      change v.length < g.val at lt
      omega
    · intro eq
      rw [eq] at lt
      omega
  rcases placement with ⟨roofAt, troughAt, rfl⟩ | ⟨two, one, rfl⟩
  · exact finalCase order inj checked long roofAt troughAt mid high below rfl
  obtain ⟨head, tail, drawn⟩ := List.exists_cons_of_ne_nil (l := drawWord x h)
    (fun eq => by simp [eq, check, simpleCenterline] at checked)
  obtain ⟨pre, last, bound, mirror, xs, hs, ord, inj', e, points, valid, _, read, _, index, pointData, gapData⟩ :=
    exists_indexed_reversal_geometry order inj checked drawn
  let v := word (pre ++ [last])
  have length : v.length = w.length := (congrArg List.length read).trans (reverseWord_length w)
  have terminal : e 0 = Fin.last v.length := Fin.ext (by rw [index]; simp [length])
  have roofAt : (e g).val + 2 = v.length := by rw [index, two, length]; omega
  have troughAt : (e p).val + 1 = v.length := by rw [index, one, length]; omega
  have levels (i : Gap w) : hs (gapRun v (e i)) = h (gapRun w i) := by
    simpa only [Segment.height, gapSegment_height] using (gapData i).1
  have size : drawingSize v = drawingSize w := by
    rw [show v = reverseWord w from read]
    simp [drawingSize, reverseWord, List.countP_map, Function.comp_def]
  obtain ⟨layout, nested⟩ := finalCase ord inj' valid (length.symm ▸ long) roofAt troughAt
    (by rwa [← terminal, levels, levels]) (by rwa [← terminal, levels, levels]) (by
      intro i notRoof notEnd notTrough
      obtain ⟨i, rfl⟩ := e.surjective i
      rw [levels, levels]
      exact below i (notRoof ∘ congrArg e) (fun eq => notEnd (eq ▸ terminal)) (notTrough ∘ congrArg e)) size
  have overlaps := (reversed_gap_span_parity g e points bound mirror pointData gapData).2.2.2.2
  exact exists_layout_of_reversed_nesting read e index levels (fun a b => (overlaps a b).1.mpr)
    layout nested first

/-- Each new tunnel has the containment relations of the preceding
tunnel with every earlier tunnel except that predecessor. -/
private theorem order_after_terminal_turns {n m : Nat} {first : Bool} {tags : Fin (n + m) → Junction}
    (base : TunnelWallOrder first (tags ∘ Fin.castLE (Nat.le_add_right n m)))
    (turns : ∀ j : Fin (n + m), n ≤ j.val → tags j = .east ∨ tags j = .west) :
    let embed := Fin.castLE (Nat.succ_le_succ (Nat.le_add_right n m))
    ∃ out : TunnelWallOrder first tags,
      (∀ a b : Wall n, out.wallRank (a.1, embed a.2) < out.wallRank (b.1, embed b.2) ↔
        base.wallRank a < base.wallRank b) ∧
      (∀ i : Fin (n + 1), i.val < n → ∀ j : Fin (n + m + 1), n ≤ j.val →
        (InsideTunnel (wallInterval out.wallRank (embed i)) (wallInterval out.wallRank j) ↔
          InsideTunnel (wallInterval base.wallRank i) (wallInterval base.wallRank (Fin.last n)))) ∧
      ∀ i j : Fin (n + m + 1), n ≤ i.val → (before : i < j) →
        TunnelStep (tags ⟨i.val, Nat.lt_of_lt_of_le before (Nat.le_of_lt_succ j.isLt)⟩) false
          (wallInterval out.wallRank i) (wallInterval out.wallRank j) := by
  induction m with
  | zero =>
      refine ⟨base, ?_, ?_, ?_⟩
      · rintro ⟨a, i⟩ ⟨b, j⟩; rfl
      · intro i _ j late
        have bound := j.isLt
        have atLast : j = Fin.last n := Fin.ext (by simp; omega)
        rw [atLast]
        rfl
      · intro i j lo lt
        have bound := j.isLt
        change i.val < j.val at lt
        omega
  | succ m ih =>
      obtain ⟨middle, compare₁, keptNest, chain⟩ := ih (tags := tags ∘ Fin.castSucc) base
        (fun j late => turns j.castSucc late)
      let port := Fin.last (n + m)
      let east := decide (tags port = .east)
      have kind : tags port = if east then .east else .west := by
        rcases turns port (Nat.le_add_right _ _) with e | w
        · simp [east, e]
        · simp [east, w]
      obtain ⟨out, compare₂, near⟩ := middle.exists_layout_after_terminal_turn_with_nesting (word := tags) east kind
      have lift (i j : Fin (n + m + 1)) :
          InsideTunnel (wallInterval out.wallRank i.castSucc) (wallInterval out.wallRank j.castSucc) ↔
          InsideTunnel (wallInterval middle.wallRank i) (wallInterval middle.wallRank j) :=
        and_congr (compare₂ (false, j) (false, i)) (compare₂ (true, i) (true, j))
      refine ⟨out, fun a b => (compare₂ _ _).trans (compare₁ a b), ?_, ?_⟩
      · intro i early j late
        induction j using Fin.lastCases with
        | last =>
            have different : (i.castLE (Nat.succ_le_succ (Nat.le_add_right n m))) ≠ port :=
              fun eq => by have atPort := congrArg Fin.val eq; change i.val = n + m at atPort; omega
            exact (near _ different).1.trans (keptNest i early port (Nat.le_add_right _ _))
        | cast j => exact (lift _ _).trans (keptNest i early j late)
      · intro i j late before
        induction i using Fin.lastCases with
        | last => exact (not_lt_of_ge (Fin.le_last _) before).elim
        | cast i =>
            induction j using Fin.lastCases with
            | last =>
                by_cases eq : i = port
                · subst i
                  have step := out.step port
                  change TunnelStep (tags port) false _ _
                  rcases turns port (Nat.le_add_right _ _) with e | w
                  · rw [e] at step ⊢
                    exact step
                  · rw [w] at step ⊢
                    exact step
                · have earlier : i < port := lt_of_le_of_ne (Fin.le_last _) eq
                  have inside := chain i port late earlier
                  let cut : Fin (n + m + 1) := ⟨i.val, i.isLt⟩
                  change TunnelStep (tags cut) false _ _ at inside ⊢
                  rcases turns cut late with e | w
                  · rw [e] at inside ⊢
                    exact (near i eq).2.mpr inside
                  · rw [w] at inside ⊢
                    exact (near i eq).1.mpr inside
            | cast j =>
                have inside := chain i j late (Fin.castSucc_lt_castSucc_iff.mp before)
                let cut : Fin (n + m + 1) := ⟨i.val, i.isLt⟩
                change TunnelStep (tags cut) false _ _ at inside ⊢
                rcases turns cut late with e | w
                · rw [e] at inside ⊢
                  exact (lift j i).mpr inside
                · rw [w] at inside ⊢
                  exact (lift i j).mpr inside

/-- Earlier gaps touching the cap or a later gap reach past the cap's
starting station in its direction of traversal. -/
def FinalCapContacts {w : List Junction} (x : WordPoint w → Nat) (p : Gap w) : Prop :=
  ∀ a b : Gap w, a.val < p.val → p.val ≤ b.val → GapOverlap x a b →
    if x p.castSucc < x p.succ then x p.castSucc < x (gapRight w a)
    else x (gapLeft w a) < x p.castSucc

/-- Any ascending, unmarked suffix can be replaced by its lowest run
when the earlier overlaps all reach the extended cap. -/
def AscendingFinalRuns {w : List Junction} (x : WordPoint w → Nat) (h : RunIndex w → Nat) : Prop :=
  ∃ (pre : List Run) (roof : Run) (tail : List Run) (p : Gap w),
    drawWord x h = pre ++ roof :: tail ∧ pre ≠ [] ∧ tail ≠ [] ∧
    (∀ r ∈ roof :: tail, r.marks = []) ∧
    (roof :: tail).Pairwise (fun a b => a.height < b.height) ∧
    (∀ r ∈ pre, r.height < roof.height) ∧
    p.val = (word pre).length + 1 ∧ FinalCapContacts x p

private theorem word_append_unmarked_turns (pre : List Run) (roof : Run) (tail : List Run)
    (blank : ∀ r ∈ tail, r.marks = []) :
    ∃ turns : List Junction, word (pre ++ roof :: tail) = word (pre ++ [roof]) ++ turns ∧
      turns.length = tail.length ∧ ∀ j ∈ turns, j = .east ∨ j = .west := by
  induction tail generalizing pre roof with
  | nil => exact ⟨[], by simp, rfl, by simp⟩
  | cons next tail ih =>
      obtain ⟨turns, read, length, labels⟩ :=
        ih (pre ++ [roof]) next (fun r mem => blank r (List.mem_cons_of_mem _ mem))
      let tag := if next.height < roof.height then Junction.east else Junction.west
      have step := word_snoc_unmarked pre roof next (blank next List.mem_cons_self)
      refine ⟨tag :: turns, ?_, by simp [length], ?_⟩
      · rw [show pre ++ roof :: next :: tail = (pre ++ [roof]) ++ next :: tail by
          simp [List.append_assoc], read, step]
        simp [tag, List.append_assoc]
      · intro j mem
        rcases List.mem_cons.mp mem with rfl | old
        · dsimp [tag]; split <;> simp
        · exact labels j old

/-- For two overlapping suffix runs, their relative heights agree with
the turn immediately after the earlier run. -/
def FinalRunOverlaps {w : List Junction} (x : WordPoint w → Nat) (p : Gap w) (runs : List Run) : Prop :=
  ∀ (a b : Gap w), p.val ≤ a.val → a.val < b.val → GapOverlap x a b →
    ∀ i j k : Fin runs.length, i.val = a.val - p.val → j.val = b.val - p.val → k.val = i.val + 1 →
      (runs[i].height < runs[j].height ↔ runs[i].height < runs[k].height)

/-- An unmarked final chain sits above the retained runs and can be
restored by inserting its tunnels beside their predecessors. -/
def MixedFinalRuns {w : List Junction} (x : WordPoint w → Nat) (h : RunIndex w → Nat) : Prop :=
  ∃ (pre : List Run) (roof : Run) (tail : List Run) (p : Gap w),
    drawWord x h = pre ++ roof :: tail ∧ pre ≠ [] ∧ tail ≠ [] ∧
    (∀ r ∈ roof :: tail, r.marks = []) ∧
    (∀ r ∈ pre, ∀ s ∈ roof :: tail, r.height < s.height) ∧
    p.val = (word pre).length + 1 ∧ FinalCapContacts x p ∧ FinalRunOverlaps x p (roof :: tail)

theorem MixedFinalRuns.exists_layout {w : List Junction} {x : WordPoint w → Nat}
    {h : RunIndex w → Nat} {order : WordDrawingOrder x h} {inj : Function.Injective h}
    (shape : MixedFinalRuns x h) (checked : check (drawWord x h) = true)
    (smaller : ∀ v : List Junction, drawingSize v < drawingSize w → CompatibleDrawingOrders v)
    (first : Bool) : ∃ layout : TunnelWallOrder first w.get, RespectsTunnelNesting layout x h := by
  obtain ⟨pre, roof, tail, p, drawn, nonempty, drops, blank, low, pAt, contacts, agrees⟩ := shape
  let short := word pre ++ [Junction.west]
  let cap := Fin.last short.length
  let k := tail.length
  have roofEmpty : roof.marks = [] := blank _ List.mem_cons_self
  have preRoof : word (pre ++ [roof]) = short := by
    have snoc := word_snoc_unmarked pre.dropLast (pre.getLast nonempty) roof roofEmpty
    rwa [List.dropLast_append_getLast nonempty,
      ite_eq_right (low _ (List.getLast_mem nonempty) _ List.mem_cons_self).not_gt] at snoc
  obtain ⟨suffix, suffixRead, suffixLength, suffixTurns⟩ :=
    word_append_unmarked_turns pre roof tail (fun r mem => blank r (List.mem_cons_of_mem _ mem))
  have read : w = short ++ suffix := by rw [← word_drawWord_of_order order, drawn, suffixRead, preRoof]
  have length : short.length + k = w.length := by simp [read, suffixLength, k]
  have small : drawingSize short < drawingSize w := by
    have positive : 0 < k := List.length_pos_iff.mpr drops
    rw [read]
    simp only [drawingSize, List.length_append, suffixLength, List.countP_append]
    omega
  have pCol : p.val = short.length := by simpa [short] using pAt
  let embed (i : Gap short) : Gap w :=
    (i.castLE (Nat.succ_le_succ (Nat.le_add_right short.length k))).cast (congrArg (· + 1) length)
  let cutoff (i : Gap w) (late : p.val ≤ i.val) : Fin (roof :: tail).length :=
    ⟨i.val - p.val, by have := i.isLt; simp only [List.length_cons]; omega⟩
  have suffixHeight (i : Gap w) (late : p.val ≤ i.val) :
      (roof :: tail)[cutoff i late].height = h (gapRun w i) :=
    (terminal_run_data order drawn blank (cutoff i late) i (by
      simp only [cutoff, List.length_cons]; omega)).1
  have pHeight : roof.height = h (gapRun w p) := by
    simpa [cutoff] using suffixHeight p le_rfl
  have roofRead : (gapSegment order inj p).run = roof := by
    apply drawWord_run_eq_of_height inj (gapSegment order inj p).runMem
      (drawn.symm ▸ List.mem_append_right _ List.mem_cons_self)
    exact (gapSegment_height order inj p).trans pHeight.symm
  obtain ⟨_, ends, points⟩ := unmarked_gap_run_endpoints order inj checked (roofRead.symm ▸ roofEmpty)
  obtain ⟨start, finish⟩ := Prod.mk.inj (ends.symm.trans points)
  rw [roofRead] at start finish
  obtain ⟨base, prefixNest, capNest, prefixLow⟩ := exists_terminal_roof_order order inj checked
    (by simpa only [List.append_assoc, List.singleton_append] using drawn) nonempty roofEmpty
    (fun r mem => ⟨low r mem _ List.mem_cons_self, fun s sm => low r mem s (List.mem_cons_of_mem _ sm)⟩)
    (fun a b earlier later overlap => by
      have before : a.val < p.val := by simpa [pAt] using earlier
      have after : p.val ≤ b.val := by simpa [pAt] using later
      simpa only [Run.forward, start, finish, decide_eq_true_eq] using contacts a b before after overlap)
    smaller small first embed (fun _ => rfl)
  let tags : Fin (short.length + k) → Junction := w.get ∘ Fin.cast length
  let incl := Fin.castLE (Nat.le_add_right short.length k)
  have labels : tags ∘ incl = short.get := by
    funext i
    change w[i.val] = short[i.val]
    rw [List.getElem_of_eq read, List.getElem_append_left i.isLt]
  have turns (i : Fin (short.length + k)) (late : short.length ≤ i.val) : tags i = .east ∨ tags i = .west := by
    change w[i.val] = .east ∨ w[i.val] = .west
    simp only [List.getElem_of_eq read, List.getElem_append_right late]
    exact suffixTurns _ (List.getElem_mem _)
  let shifted : TunnelWallOrder first (tags ∘ incl) :=
    cast (congrArg (TunnelWallOrder first) labels.symm) base
  have castRank {u v : Fin short.length → Junction} (eq : u = v) (a : TunnelWallOrder first u) :
      (cast (congrArg (TunnelWallOrder first) eq) a).wallRank = a.wallRank := by cases eq; rfl
  obtain ⟨out, compared, keptNest, chain⟩ := order_after_terminal_turns shifted turns
  have shiftedRanks : shifted.wallRank = base.wallRank := castRank labels.symm base
  rw [shiftedRanks] at compared keptNest
  have assemble {m : Nat} (len : short.length + k = m) (tags : Fin m → Junction)
      (out : TunnelWallOrder first (tags ∘ Fin.cast len)) :
      ∃ layout : TunnelWallOrder first tags, ∀ i j : Fin (short.length + k + 1),
        InsideTunnel (wallInterval out.wallRank i) (wallInterval out.wallRank j) →
        InsideTunnel (wallInterval layout.wallRank (i.cast (congrArg (· + 1) len)))
          (wallInterval layout.wallRank (j.cast (congrArg (· + 1) len))) := by
    subst m
    exact ⟨out, fun _ _ h => h⟩
  obtain ⟨layout, transport⟩ := assemble length w.get out
  have keep (i j : Gap short) (inside : InsideTunnel (wallInterval base.wallRank i)
      (wallInterval base.wallRank j)) :
      InsideTunnel (wallInterval layout.wallRank (embed i)) (wallInterval layout.wallRank (embed j)) :=
    transport _ _ ⟨(compared (false, j) (false, i)).mpr inside.1, (compared (true, i) (true, j)).mpr inside.2⟩
  have earlier (i : Gap w) (lt : i.val < p.val) : ∃ j : Gap short, embed j = i ∧ j ≠ cap := by
    let j : Gap short := ⟨i.val, by omega⟩
    exact ⟨j, Fin.ext rfl, fun eq => lt.ne ((congrArg Fin.val eq).trans pCol.symm)⟩
  let uncast := Fin.cast (congrArg (· + 1) length.symm)
  have uncastBack (i : Gap w) : (uncast i).cast (congrArg (· + 1) length) = i := Fin.ext rfl
  have suffixNest {a b : Gap w} (late : p.val ≤ a.val) (ab : a.val < b.val) (ov : GapOverlap x a b) :
      (h (gapRun w a) < h (gapRun w b) →
        InsideTunnel (wallInterval layout.wallRank a) (wallInterval layout.wallRank b)) ∧
      (h (gapRun w b) < h (gapRun w a) →
        InsideTunnel (wallInterval layout.wallRank b) (wallInterval layout.wallRank a)) := by
    let j : Fin w.length := ⟨a.val, by have := b.isLt; omega⟩
    have atA : j.castSucc = a := Fin.ext rfl
    have nextLate : p.val ≤ j.succ.val := by change p.val ≤ a.val + 1; omega
    have bLate := late.trans ab.le
    have orderHere := agrees a b late ab ov (cutoff a late) (cutoff b bLate) (cutoff j.succ nextLate)
      rfl rfl (by change a.val + 1 - p.val = a.val - p.val + 1; omega)
    rw [suffixHeight a late, suffixHeight b bLate, suffixHeight j.succ nextLate, ← atA] at orderHere
    have inside := chain (uncast a) (uncast b) (pCol.symm.trans_le late) ab
    change TunnelStep (w.get j) false _ _ at inside
    rcases turns (j.cast length.symm) (pCol.symm.trans_le late) with east | west
    · change w.get j = .east at east
      rw [east] at inside
      have down := order.east j east
      refine ⟨fun lt => (down.not_gt (orderHere.mp (atA.symm ▸ lt))).elim, fun _ => ?_⟩
      simpa only [uncastBack] using transport _ _ inside
    · change w.get j = .west at west
      rw [west] at inside
      have up := atA ▸ orderHere.mpr (order.west j west)
      refine ⟨fun _ => ?_, fun lt => (up.not_gt lt).elim⟩
      simpa only [uncastBack] using transport _ _ inside
  refine ⟨layout, fun a b lt overlap => ?_⟩
  by_cases aOld : a.val < p.val
  · obtain ⟨i, rfl, early⟩ := earlier a aOld
    by_cases bOld : b.val < p.val
    · obtain ⟨j, rfl, before⟩ := earlier b bOld
      exact keep i j (prefixNest i j early before lt overlap)
    have late : short.length ≤ b.val := by omega
    have iEarly : i.val < short.length := by change (embed i).val < short.length; omega
    have inside := (keptNest i iEarly (uncast b) late).mpr (capNest i early b late overlap)
    simpa only [uncastBack] using transport _ _ inside
  · have aLate := Nat.le_of_not_gt aOld
    have bLate : p.val ≤ b.val := by
      by_contra! oldB
      obtain ⟨j, rfl, early⟩ := earlier b oldB
      have lowA : h (gapRun w (embed j)) < h (gapRun w a) := by
        by_cases eq : a = p
        · exact eq.symm ▸ pHeight ▸ (prefixLow j early).1
        · have later : p.val < a.val := lt_of_le_of_ne aLate (fun pos => eq (Fin.ext pos).symm)
          have indexPos : 0 < (cutoff a aLate).val := by simp only [cutoff]; omega
          let i : Fin tail.length := ⟨(cutoff a aLate).val - 1, by have := (cutoff a aLate).isLt; simp at this; omega⟩
          have iAt : i.succ = cutoff a aLate := Fin.ext (by simp only [i, Fin.val_succ]; omega)
          have height := suffixHeight a aLate
          rw [← iAt] at height
          change tail[i].height = h (gapRun w a) at height
          exact height ▸ (prefixLow j early).2 _ (List.getElem_mem _)
      exact lowA.not_gt lt
    rcases lt_trichotomy a.val b.val with ab | eq | ba
    · exact (suffixNest aLate ab overlap).1 lt
    · exact (lt.ne (congrArg (h ∘ gapRun w) (Fin.ext eq))).elim
    · exact (suffixNest bLate ba overlap.symm).2 lt

theorem AscendingFinalRuns.exists_layout {w : List Junction} {x : WordPoint w → Nat}
    {h : RunIndex w → Nat} {order : WordDrawingOrder x h} {inj : Function.Injective h}
    (shape : AscendingFinalRuns x h) (checked : check (drawWord x h) = true)
    (smaller : ∀ v : List Junction, drawingSize v < drawingSize w → CompatibleDrawingOrders v)
    (first : Bool) : ∃ layout : TunnelWallOrder first w.get, RespectsTunnelNesting layout x h := by
  obtain ⟨pre, roof, tail, p, drawn, nonempty, drops, blank, rising, low, pAt, contacts⟩ := shape
  have mixed : MixedFinalRuns x h := by
    refine ⟨pre, roof, tail, p, drawn, nonempty, drops, blank, ?_, pAt, contacts, ?_⟩
    · intro r mem s atEnd
      rcases List.mem_cons.mp atEnd with rfl | later
      · exact low r mem
      · exact (low r mem).trans ((List.pairwise_cons.mp rising).1 s later)
    · intro a b late before _ i j k ai bj ck
      have rise := List.pairwise_iff_getElem.mp rising
      have ij := rise _ _ i.isLt j.isLt (by omega)
      have ik := rise _ _ i.isLt k.isLt (by omega)
      exact iff_of_true ij ik
  exact mixed.exists_layout (order := order) (inj := inj) checked smaller first

/-- The three highest gaps ascend at the final end and the cap reaches
the required overlaps. -/
def AscendingTerminalCeilings {w : List Junction} (x : WordPoint w → Nat) (h : RunIndex w → Nat)
    (g q : Gap w) : Prop :=
  ∃ p : Gap w, g = Fin.last w.length ∧ q.val + 1 = w.length ∧ p.val + 2 = w.length ∧
    h (gapRun w p) < h (gapRun w q) ∧
    (∀ i : Gap w, i.val < p.val → h (gapRun w i) < h (gapRun w p)) ∧
    FinalCapContacts x p

/-- A chain consisting of the three highest runs is one instance of
the ascending suffix reduction. -/
theorem AscendingTerminalCeilings.exists_layout {w : List Junction} {x : WordPoint w → Nat}
    {h : RunIndex w → Nat} {g q : Gap w} {order : WordDrawingOrder x h} {inj : Function.Injective h}
    (shape : AscendingTerminalCeilings x h g q) (checked : check (drawWord x h) = true)
    (long : 2 < w.length) (top : h (gapRun w q) < h (gapRun w g))
    (smaller : ∀ v : List Junction, drawingSize v < drawingSize w → CompatibleDrawingOrders v)
    (first : Bool) : ∃ layout : TunnelWallOrder first w.get, RespectsTunnelNesting layout x h := by
  obtain ⟨p, rfl, qAt, pAt, mid, lower, contacts⟩ := shape
  obtain ⟨pre, roof, higher, last, drawn, nonempty, rb, hb, lb, hp, hq, ht, old⟩ :=
    three_final_runs_above order long pAt qAt le_rfl mid.ne top.ne lower
  have firstUp : roof.height < higher.height := by rwa [← hp, ← hq]
  have secondUp : higher.height < last.height := by rwa [← hq, ← ht]
  have blank : ∀ r ∈ [roof, higher, last], r.marks = [] := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro r (rfl | rfl | rfl)
    · exact rb
    · exact hb
    · exact lb
  have rising : [roof, higher, last].Pairwise (fun a b => a.height < b.height) := by
    simp [List.pairwise_cons, firstUp, secondUp, firstUp.trans secondUp]
  have low (r : Run) (mem : r ∈ pre) : r.height < roof.height := hp ▸ old r mem
  have prefixRead : word (pre ++ [roof]) = word pre ++ [Junction.west] := by
    have snoc := word_snoc_unmarked pre.dropLast (pre.getLast nonempty) roof rb
    rwa [List.dropLast_append_getLast nonempty,
      ite_eq_right (low _ (List.getLast_mem nonempty)).not_gt] at snoc
  obtain ⟨_, read, length, _⟩ := word_append_unmarked_turns pre roof [higher, last]
    (fun r mem => blank r (List.mem_cons_of_mem _ mem))
  have n : w.length = (word pre).length + 3 := by
    rw [← word_drawWord_of_order order, drawn, read, prefixRead]
    simp [length]
  have chain : AscendingFinalRuns x h :=
    ⟨pre, roof, [higher, last], p, drawn, nonempty, by simp, blank, rising, low, by omega, contacts⟩
  exact chain.exists_layout (order := order) (inj := inj) checked smaller first

/-- Later gaps touching the cap or an earlier gap reach past the cap's
finishing station toward its start. -/
def InitialCapContacts {w : List Junction} (x : WordPoint w → Nat) (p : Gap w) : Prop :=
  ∀ a b : Gap w, p.val < a.val → b.val ≤ p.val → GapOverlap x a b →
    if x p.succ < x p.castSucc then x p.succ < x (gapRight w a)
    else x (gapLeft w a) < x p.succ

private theorem final_cap_contacts_of_reversal
    {w v : List Junction} {x : WordPoint w → Nat} {h : RunIndex w → Nat}
    {xs : WordPoint v → Nat} {hs : RunIndex v → Nat}
    {order : WordDrawingOrder x h} {inj : Function.Injective h}
    {ord : WordDrawingOrder xs hs} {inj' : Function.Injective hs}
    {p : Gap w} (contacts : InitialCapContacts x p)
    (e : Gap w ≃ Gap v) (points : WordPoint w ≃ WordPoint v) (bound : Nat) (mirror : Bool)
    (index : ∀ i : Gap w, (e i).val = w.length - i.val)
    (pointData : ∀ i : WordPoint w, (points i).val = w.length + 1 - i.val ∧
      xs (points i) = if mirror then bound - x i else x i)
    (gapData : ∀ i : Gap w,
      (gapSegment ord inj' (e i)).height = (gapSegment order inj i).height ∧
      let a := gapSegment order inj i
      let b := gapSegment ord inj' (e i)
      a.left ≤ bound ∧ a.right ≤ bound ∧
      (b.left, b.right) = if mirror then (bound - a.right, bound - a.left) else (a.left, a.right)) :
    FinalCapContacts xs (e p) := by
  have firstPoint : points p.succ = (e p).castSucc := Fin.ext (by
    rw [(pointData _).1, Fin.val_succ, Fin.val_castSucc, index]; omega)
  have lastPoint : points p.castSucc = (e p).succ := Fin.ext (by
    rw [(pointData _).1, Fin.val_castSucc, Fin.val_succ, index]; omega)
  have start := (pointData p.succ).2
  have finish := (pointData p.castSucc).2
  rw [firstPoint] at start
  rw [lastPoint] at finish
  have width := order.gaps p
  obtain ⟨_, leftBound, rightBound, _⟩ := gapData p
  change x (gapLeft w p) ≤ bound at leftBound
  change x (gapRight w p) ≤ bound at rightBound
  have overlaps := (reversed_gap_span_parity p e points bound mirror pointData gapData).2.2.2.2
  intro i j earlier later overlap
  obtain ⟨a, rfl⟩ := e.surjective i
  obtain ⟨b, rfl⟩ := e.surjective j
  rw [index, index] at earlier later
  have bBound := Nat.le_of_lt_succ b.isLt
  have pBound := Nat.le_of_lt_succ p.isLt
  have side := contacts a b (by omega) (by omega) ((overlaps a b).1.mp overlap)
  obtain ⟨_, aLeft, aRight, edges⟩ := gapData a
  change x (gapLeft w a) ≤ bound at aLeft
  change x (gapRight w a) ≤ bound at aRight
  change (xs (gapLeft v (e a)), xs (gapRight v (e a))) =
    (if mirror then (bound - x (gapRight w a), bound - x (gapLeft w a))
     else (x (gapLeft w a), x (gapRight w a))) at edges
  change if xs (e p).castSucc < xs (e p).succ then xs (e p).castSucc < xs (gapRight v (e a))
    else xs (gapLeft v (e a)) < xs (e p).castSucc
  cases mirror <;> cases dir : goingRight w p.val <;>
    simp only [gapLeft, gapRight, dir, Bool.false_eq_true, ite_false, ite_true] at width leftBound rightBound <;>
    simp only [Bool.false_eq_true, ite_false, ite_true, Prod.mk.injEq] at start finish edges <;>
    obtain ⟨left, right⟩ := edges <;>
    simp only [start, finish, left, right] <;>
    split at side <;> split <;> omega

/-- An unmarked initial chain descends to a cap above the remaining
runs. The cap can be extended to preserve all overlaps with the chain. -/
def DescendingInitialRuns {w : List Junction} (x : WordPoint w → Nat) (h : RunIndex w → Nat) : Prop :=
  ∃ (leading : List Run) (roof : Run) (rest : List Run) (p : Gap w),
    drawWord x h = leading ++ roof :: rest ∧ leading ≠ [] ∧ rest ≠ [] ∧
    (∀ r ∈ leading ++ [roof], r.marks = []) ∧
    (leading ++ [roof]).Pairwise (fun a b => b.height < a.height) ∧
    (∀ r ∈ rest, r.height < roof.height) ∧ p.val = leading.length ∧ InitialCapContacts x p

/-- In an initial chain, the heights of overlapping runs agree with
the turn before the later run, read toward the initial endpoint. -/
def InitialRunOverlaps {w : List Junction} (x : WordPoint w → Nat) (p : Gap w) (runs : List Run) : Prop :=
  ∀ (a b : Gap w), b.val ≤ p.val → a.val < b.val → GapOverlap x a b →
    ∀ i j k : Fin runs.length, i.val = a.val → j.val = b.val → k.val + 1 = j.val →
      (runs[j].height < runs[i].height ↔ runs[j].height < runs[k].height)

private theorem final_run_overlaps_of_reversal
    {w v : List Junction} {x : WordPoint w → Nat} {xs : WordPoint v → Nat}
    {p : Gap w} {runs : List Run} (count : runs.length = p.val + 1)
    (e : Gap w ≃ Gap v) (bound : Nat) (mirror : Bool)
    (index : ∀ i : Gap w, (e i).val = w.length - i.val)
    (overlaps : ∀ a b : Gap w, GapOverlap xs (e a) (e b) ↔ GapOverlap x a b)
    (agrees : InitialRunOverlaps x p runs) :
    FinalRunOverlaps xs (e p) (reverseRuns runs bound mirror) := by
  let back (i : Fin (reverseRuns runs bound mirror).length) : Fin runs.length :=
    (i.cast (by simp [reverseRuns])).rev
  have backPos (i : Fin (reverseRuns runs bound mirror).length) : (back i).val = p.val - i.val := by
    simp only [back, Fin.val_rev, Fin.val_cast, count]
    omega
  have backHeight (i : Fin (reverseRuns runs bound mirror).length) :
      (reverseRuns runs bound mirror)[i].height = runs[back i].height := by
    change (reverseRuns runs bound mirror)[i.val].height = runs[(back i).val].height
    simp only [reverseRuns, List.getElem_map, List.getElem_reverse, reverseRun]
    exact congrArg Run.height (getElem_congr_idx (by rw [backPos, count]; omega))
  intro a b late within overlap i j k ai bj ck
  obtain ⟨u, rfl⟩ := e.surjective a
  obtain ⟨t, rfl⟩ := e.surjective b
  rw [index, index] at late within
  rw [index, index] at ai bj
  have pBound := Nat.le_of_lt_succ p.isLt
  have uBound := Nat.le_of_lt_succ u.isLt
  have tBound := Nat.le_of_lt_succ t.isLt
  have iAt : (back i).val = u.val := by rw [backPos]; omega
  have jAt : (back j).val = t.val := by rw [backPos]; omega
  have next : (back k).val + 1 = (back i).val := by
    have kLt := k.isLt
    simp only [reverseRuns, List.length_map, List.length_reverse, count] at kLt
    rw [backPos, backPos]
    omega
  rw [backHeight i, backHeight j, backHeight k]
  exact agrees t u (by omega) (by omega) ((overlaps u t).mp overlap).symm
    (back j) (back i) (back k) jAt iAt next

/-- An unmarked initial chain can be restored by inserting its tunnels
from the cap toward the initial endpoint. -/
def MixedInitialRuns {w : List Junction} (x : WordPoint w → Nat) (h : RunIndex w → Nat) : Prop :=
  ∃ (leading : List Run) (roof : Run) (rest : List Run) (p : Gap w),
    drawWord x h = leading ++ roof :: rest ∧ leading ≠ [] ∧ rest ≠ [] ∧
    (∀ r ∈ leading ++ [roof], r.marks = []) ∧
    (∀ r ∈ rest, ∀ s ∈ leading ++ [roof], r.height < s.height) ∧
    p.val = leading.length ∧ InitialCapContacts x p ∧ InitialRunOverlaps x p (leading ++ [roof])

theorem MixedInitialRuns.exists_layout {w : List Junction} {x : WordPoint w → Nat}
    {h : RunIndex w → Nat} {order : WordDrawingOrder x h} {inj : Function.Injective h}
    (shape : MixedInitialRuns x h) (checked : check (drawWord x h) = true)
    (smaller : ∀ v : List Junction, drawingSize v < drawingSize w → CompatibleDrawingOrders v)
    (first : Bool) : ∃ layout : TunnelWallOrder first w.get, RespectsTunnelNesting layout x h := by
  obtain ⟨leading, roof, rest, p, drawn, leadingNe, restNe, blank, low, pAt, contacts, agrees⟩ := shape
  obtain ⟨head, tail, cons⟩ := List.exists_cons_of_ne_nil (l := drawWord x h) (by rw [drawn]; simp)
  obtain ⟨pre, last, bound, mirror, xs, hs, ord, inj', e, points, valid, drawing, reversed, read, _,
    index, pointData, gapData⟩ := exists_indexed_reversal_geometry_with_runs order inj checked cons
  let v := word (pre ++ [last])
  let before := reverseRuns rest bound mirror
  let cap := reverseRun bound mirror roof
  let after := reverseRuns leading bound mirror
  have vDrawn : drawWord xs hs = before ++ cap :: after := by
    rw [drawing, reversed, ← cons, drawn]
    simp [before, cap, after, reverseRuns, List.reverse_append, List.map_append, List.append_assoc]
  have beforeNe : before ≠ [] := by simpa [before, reverseRuns] using restNe
  have afterNe : after ≠ [] := by simpa [after, reverseRuns] using leadingNe
  have capAfter : cap :: after = reverseRuns (leading ++ [roof]) bound mirror := by
    simp [cap, after, reverseRuns, List.reverse_append]
  have newBlank : ∀ r ∈ cap :: after, r.marks = [] := by
    rw [capAfter]
    intro r mem
    obtain ⟨s, old, rfl⟩ := List.mem_map.mp mem
    simpa [reverseRun] using blank s (List.mem_reverse.mp old)
  have newLow (r : Run) (mem : r ∈ before) (s : Run) (high : s ∈ cap :: after) : r.height < s.height := by
    rw [capAfter] at high
    obtain ⟨a, old, rfl⟩ := List.mem_map.mp mem
    obtain ⟨b, raised, rfl⟩ := List.mem_map.mp high
    exact low a (List.mem_reverse.mp old) b (List.mem_reverse.mp raised)
  have capRead : word (before ++ [cap]) = word before ++ [Junction.west] := by
    have snoc := word_snoc_unmarked before.dropLast (before.getLast beforeNe) cap (newBlank _ List.mem_cons_self)
    rwa [List.dropLast_append_getLast beforeNe,
      ite_eq_right (newLow _ (List.getLast_mem beforeNe) _ List.mem_cons_self).not_gt] at snoc
  have vLen : v.length = (word before).length + 1 + leading.length := by
    obtain ⟨turns, suffix, count, _⟩ := word_append_unmarked_turns before cap after
      (fun r mem => newBlank r (List.mem_cons_of_mem _ mem))
    change (word (pre ++ [last])).length = _
    rw [← word_drawWord_of_order ord, vDrawn, suffix, capRead]
    simp [count, after, reverseRuns]
    omega
  have length : v.length = w.length := (congrArg List.length read).trans (reverseWord_length w)
  have capAt : (e p).val = (word before).length + 1 := by rw [index, pAt, ← length]; omega
  have overlaps := (reversed_gap_span_parity p e points bound mirror pointData gapData).2.2.2.2
  have finalAgrees : FinalRunOverlaps xs (e p) (cap :: after) := by
    rw [capAfter]
    exact final_run_overlaps_of_reversal (by simp [pAt]) e bound mirror index
      (fun a b => (overlaps a b).1) agrees
  have chain : MixedFinalRuns xs hs :=
    ⟨before, cap, after, e p, vDrawn, beforeNe, afterNe, newBlank, newLow, capAt,
      final_cap_contacts_of_reversal contacts e points bound mirror index pointData gapData, finalAgrees⟩
  have size : drawingSize v = drawingSize w := by
    rw [show v = reverseWord w from read]
    simp [drawingSize, reverseWord, List.countP_map, Function.comp_def]
  obtain ⟨layout, nested⟩ := chain.exists_layout (order := ord) (inj := inj') valid
    (fun u lt => smaller u (lt.trans_eq size)) first
  have levels (i : Gap w) : hs (gapRun v (e i)) = h (gapRun w i) := by
    simpa only [Segment.height, gapSegment_height] using (gapData i).1
  exact exists_layout_of_reversed_nesting read e index levels (fun a b => (overlaps a b).1.mpr)
    layout nested first

theorem DescendingInitialRuns.exists_layout {w : List Junction} {x : WordPoint w → Nat}
    {h : RunIndex w → Nat} {order : WordDrawingOrder x h} {inj : Function.Injective h}
    (shape : DescendingInitialRuns x h) (checked : check (drawWord x h) = true)
    (smaller : ∀ v : List Junction, drawingSize v < drawingSize w → CompatibleDrawingOrders v)
    (first : Bool) : ∃ layout : TunnelWallOrder first w.get, RespectsTunnelNesting layout x h := by
  obtain ⟨leading, roof, rest, p, drawn, leadingNe, restNe, blank, falling, low, pAt, contacts⟩ := shape
  have mixed : MixedInitialRuns x h := by
    refine ⟨leading, roof, rest, p, drawn, leadingNe, restNe, blank, ?_, pAt, contacts, ?_⟩
    · intro r mem s inside
      rcases List.mem_append.mp inside with high | atRoof
      · exact (low r mem).trans ((List.pairwise_append.mp falling).2.2 s high roof (List.mem_singleton_self _))
      · rw [List.mem_singleton.mp atRoof]
        exact low r mem
    · intro a b _ before _ i j k aAt bAt previous
      have down := List.pairwise_iff_getElem.mp falling
      exact iff_of_true (down _ _ i.isLt j.isLt (by omega)) (down _ _ k.isLt j.isLt (by omega))
  exact mixed.exists_layout (order := order) (inj := inj) checked smaller first

/-- The three highest gaps descend from the initial end and the cap
reaches the required overlaps. -/
def DescendingInitialCeilings {w : List Junction} (x : WordPoint w → Nat) (h : RunIndex w → Nat)
    (g q : Gap w) : Prop :=
  ∃ p : Gap w, g = 0 ∧ q.val = 1 ∧ p.val = 2 ∧
    h (gapRun w p) < h (gapRun w q) ∧
    (∀ i : Gap w, p.val < i.val → h (gapRun w i) < h (gapRun w p)) ∧
    InitialCapContacts x p

/-- Reverse the drawing to use the repair for three ascending final gaps. -/
theorem DescendingInitialCeilings.exists_layout {w : List Junction} {x : WordPoint w → Nat}
    {h : RunIndex w → Nat} {g q : Gap w} {order : WordDrawingOrder x h} {inj : Function.Injective h}
    (shape : DescendingInitialCeilings x h g q) (checked : check (drawWord x h) = true)
    (long : 2 < w.length) (top : h (gapRun w q) < h (gapRun w g))
    (smaller : ∀ v : List Junction, drawingSize v < drawingSize w → CompatibleDrawingOrders v)
    (first : Bool) : ∃ layout : TunnelWallOrder first w.get, RespectsTunnelNesting layout x h := by
  obtain ⟨p, rfl, one, two, mid, lower, contacts⟩ := shape
  obtain ⟨head, tail, drawn⟩ := List.exists_cons_of_ne_nil (l := drawWord x h)
    (fun eq => by simp [eq, check, simpleCenterline] at checked)
  obtain ⟨pre, last, bound, mirror, xs, hs, ord, inj', e, points, valid, _, read, _, index, pointData, gapData⟩ :=
    exists_indexed_reversal_geometry order inj checked drawn
  let v := word (pre ++ [last])
  have length : v.length = w.length := (congrArg List.length read).trans (reverseWord_length w)
  have terminal : e 0 = Fin.last v.length := Fin.ext (by rw [index]; simp [length])
  have qAt : (e q).val + 1 = v.length := by rw [index, one, length]; omega
  have pAt : (e p).val + 2 = v.length := by rw [index, two, length]; omega
  have levels (i : Gap w) : hs (gapRun v (e i)) = h (gapRun w i) := by
    simpa only [Segment.height, gapSegment_height] using (gapData i).1
  have overlaps := (reversed_gap_span_parity (0 : Gap w) e points bound mirror pointData gapData).2.2.2.2
  have reversed : AscendingTerminalCeilings xs hs (e 0) (e q) := by
    refine ⟨e p, terminal, qAt, pAt, by rwa [levels, levels], ?_,
      final_cap_contacts_of_reversal contacts e points bound mirror index pointData gapData⟩
    intro j earlier
    obtain ⟨i, rfl⟩ := e.surjective j
    rw [index, index] at earlier
    rw [levels, levels]
    exact lower i (by omega)
  have size : drawingSize v = drawingSize w := by
    rw [show v = reverseWord w from read]
    simp [drawingSize, reverseWord, List.countP_map, Function.comp_def]
  obtain ⟨layout, nested⟩ := reversed.exists_layout (order := ord) (inj := inj') valid (length.symm ▸ long)
    (by rwa [levels, levels]) (fun u lt => smaller u (lt.trans_eq size)) first
  exact exists_layout_of_reversed_nesting read e index levels (fun a b => (overlaps a b).1.mpr)
    layout nested first

/-- Below the two top gaps at an endpoint, the third gap can be raised
past lower runs that it misses. Its run consists of just that gap. -/
def RaisableTerminalCap {w : List Junction} (x : WordPoint w → Nat) (h : RunIndex w → Nat)
    (g q : Gap w) : Prop :=
  ∃ p : Gap w, h (gapRun w p) < h (gapRun w q) ∧
    (∀ i : Gap w, i ≠ p → gapRun w i ≠ gapRun w p) ∧
    (∀ i t, RunContains x p t → RunContains x i t → h (gapRun w i) < h (gapRun w q) →
      h (gapRun w i) ≤ h (gapRun w p)) ∧
    ((g = Fin.last w.length ∧ q.val + 1 = w.length ∧ p.val + 2 = w.length ∧ FinalCapContacts x p) ∨
      (g = 0 ∧ q.val = 1 ∧ p.val = 2 ∧ InitialCapContacts x p))

/-- Raising the cap preserves every height comparison needed by the
drawing and its tunnel nesting. The existing three-run repairs then apply. -/
theorem RaisableTerminalCap.exists_layout {w : List Junction} {x : WordPoint w → Nat}
    {h : RunIndex w → Nat} {g q : Gap w} {order : WordDrawingOrder x h} {inj : Function.Injective h}
    (shape : RaisableTerminalCap x h g q)
    (stations : ∀ {a b}, IsStation w a → x a = x b → a = b)
    (checked : check (drawWord x h) = true) (long : 2 < w.length)
    (top : h (gapRun w q) < h (gapRun w g))
    (below : ∀ i : Gap w, i ≠ g → i ≠ q → h (gapRun w i) < h (gapRun w q))
    (smaller : ∀ v : List Junction, drawingSize v < drawingSize w → CompatibleDrawingOrders v)
    (first : Bool) : ∃ layout : TunnelWallOrder first w.get, RespectsTunnelNesting layout x h := by
  obtain ⟨p, low, separate, maximal, placement⟩ := shape
  obtain ⟨hs, injective, same, fixed, level⟩ := exists_run_height_just_below inj p low maximal
  have ord := same.drawingOrder order
  have valid := same.check order inj injective (fun {_ _} => stations) checked
  have reachesQ : hs (gapRun w p) < hs (gapRun w q) := by
    rw [level, fixed _ (fun eq => low.not_ge (congrArg h eq).le)]
    omega
  have newTop : hs (gapRun w q) < hs (gapRun w g) := by
    rw [fixed _ (fun eq => low.not_ge (congrArg h eq).le),
      fixed _ (fun eq => (low.trans top).not_ge (congrArg h eq).le)]
    omega
  have belowCap {i : Gap w} (ip : i ≠ p) (ig : i ≠ g) (iq : i ≠ q) :
      hs (gapRun w i) < hs (gapRun w p) := by
    have ilow := below i ig iq
    rw [fixed _ (separate _ ip), level]
    omega
  have raisedLayout : ∃ layout : TunnelWallOrder first w.get, RespectsTunnelNesting layout x hs := by
    rcases placement with ⟨rfl, qAt, pAt, contacts⟩ | ⟨rfl, qAt, pAt, contacts⟩
    · have ascending : AscendingTerminalCeilings x hs (Fin.last w.length) q := by
        refine ⟨p, rfl, qAt, pAt, reachesQ, fun i early => belowCap (early.ne ∘ congrArg Fin.val) ?_ ?_,
          contacts⟩
        · intro eq
          rw [eq, Fin.val_last] at early
          omega
        · intro eq
          rw [eq] at early
          omega
      exact ascending.exists_layout (order := ord) (inj := injective) valid long newTop smaller first
    · have descending : DescendingInitialCeilings x hs 0 q := by
        refine ⟨p, rfl, qAt, pAt, reachesQ, fun i late => belowCap (late.ne ∘ congrArg Fin.val ∘ Eq.symm) ?_ ?_,
          contacts⟩
        · intro eq
          rw [eq] at late
          change p.val < 0 at late
          omega
        · intro eq
          rw [eq] at late
          omega
      exact descending.exists_layout (order := ord) (inj := injective) valid long newTop smaller first
  obtain ⟨layout, nested⟩ := raisedLayout
  exact ⟨layout, fun a b lt overlap => nested a b ((same.on_gap_overlap order overlap).mp lt) overlap⟩

/-- At either endpoint, an unmarked chain climbs away from its cap.
The cap can be raised above the retained runs because the retained
runs that meet it are already at or below it. -/
def RaisableTerminalRunChain {w : List Junction} (x : WordPoint w → Nat) (h : RunIndex w → Nat) : Prop :=
  ∃ (kept : List Run) (roof : Run) (removed : List Run) (p : Gap w) (threshold : Nat),
    kept ≠ [] ∧ removed ≠ [] ∧ roof.height = h (gapRun w p) ∧ roof.height < threshold ∧
    roof.marks = [] ∧ (∀ r ∈ removed, r.marks = []) ∧
    (∀ r ∈ kept, r.height < threshold) ∧ (∀ r ∈ removed, threshold ≤ r.height) ∧
    (∀ i t, RunContains x p t → RunContains x i t → h (gapRun w i) < threshold →
      h (gapRun w i) ≤ h (gapRun w p)) ∧
    ((drawWord x h = kept ++ roof :: removed ∧
      removed.Pairwise (fun a b => a.height < b.height) ∧
      p.val = (word kept).length + 1 ∧ FinalCapContacts x p) ∨
     (drawWord x h = removed ++ roof :: kept ∧
      removed.Pairwise (fun a b => b.height < a.height) ∧
      p.val = removed.length ∧ InitialCapContacts x p))

private theorem mapped_run_height_lt {runs : List Run} {f : Run → Run}
    (same : ∀ a ∈ runs, ∀ b ∈ runs, (f a).height < (f b).height ↔ a.height < b.height)
    (i j : Fin (runs.map f).length) :
    (runs.map f)[i].height < (runs.map f)[j].height ↔
      runs[i.cast (List.length_map f)].height < runs[j.cast (List.length_map f)].height := by
  change (runs.map f)[i.val].height < (runs.map f)[j.val].height ↔
    runs[i.val].height < runs[j.val].height
  rw [List.getElem_map, List.getElem_map]
  exact same _ (List.getElem_mem _) _ (List.getElem_mem _)

private theorem FinalRunOverlaps.map_heights {w : List Junction} {x : WordPoint w → Nat}
    {p : Gap w} {runs : List Run} {f : Run → Run} (agrees : FinalRunOverlaps x p runs)
    (same : ∀ a ∈ runs, ∀ b ∈ runs, (f a).height < (f b).height ↔ a.height < b.height) :
    FinalRunOverlaps x p (runs.map f) := by
  intro a b late before ov i j k ia jb next
  rw [mapped_run_height_lt same i j, mapped_run_height_lt same i k]
  exact agrees a b late before ov (i.cast (List.length_map f)) (j.cast (List.length_map f))
    (k.cast (List.length_map f)) ia jb next

private theorem InitialRunOverlaps.map_heights {w : List Junction} {x : WordPoint w → Nat}
    {p : Gap w} {runs : List Run} {f : Run → Run} (agrees : InitialRunOverlaps x p runs)
    (same : ∀ a ∈ runs, ∀ b ∈ runs, (f a).height < (f b).height ↔ a.height < b.height) :
    InitialRunOverlaps x p (runs.map f) := by
  intro a b early before ov i j k ia jb previous
  rw [mapped_run_height_lt same j i, mapped_run_height_lt same j k]
  exact agrees a b early before ov (i.cast (List.length_map f)) (j.cast (List.length_map f))
    (k.cast (List.length_map f)) ia jb previous

/-- Raise the cap of an unmarked terminal chain. The retained runs that
meet the cap are already at or below it, and the other runs in the chain
stay above the chosen height threshold. -/
def RaisableMixedTerminalRuns {w : List Junction} (x : WordPoint w → Nat) (h : RunIndex w → Nat) : Prop :=
  ∃ (kept : List Run) (roof : Run) (removed : List Run) (p : Gap w) (threshold : Nat),
    kept ≠ [] ∧ removed ≠ [] ∧ roof.height = h (gapRun w p) ∧ roof.height < threshold ∧
    roof.marks = [] ∧ (∀ r ∈ removed, r.marks = []) ∧
    (∀ r ∈ kept, r.height < threshold) ∧ (∀ r ∈ removed, threshold ≤ r.height) ∧
    (∀ i t, RunContains x p t → RunContains x i t → h (gapRun w i) < threshold →
      h (gapRun w i) ≤ h (gapRun w p)) ∧
    ((drawWord x h = kept ++ roof :: removed ∧ FinalRunOverlaps x p (roof :: removed) ∧
      p.val = (word kept).length + 1 ∧ FinalCapContacts x p) ∨
     (drawWord x h = removed ++ roof :: kept ∧ InitialRunOverlaps x p (removed ++ [roof]) ∧
      p.val = removed.length ∧ InitialCapContacts x p))

theorem RaisableMixedTerminalRuns.exists_layout {w : List Junction} {x : WordPoint w → Nat}
    {h : RunIndex w → Nat} {order : WordDrawingOrder x h} {inj : Function.Injective h}
    (shape : RaisableMixedTerminalRuns x h)
    (stations : ∀ {a b}, IsStation w a → x a = x b → a = b)
    (checked : check (drawWord x h) = true)
    (smaller : ∀ v : List Junction, drawingSize v < drawingSize w → CompatibleDrawingOrders v)
    (first : Bool) : ∃ layout : TunnelWallOrder first w.get, RespectsTunnelNesting layout x h := by
  obtain ⟨kept, roof, removed, p, threshold, keptNe, removedNe, atRoof, lowRoof,
    blankRoof, blankRemoved, lowKept, highRemoved, maximal, placement⟩ := shape
  obtain ⟨hs, injective, same, fixed, level⟩ :=
    exists_run_height_just_below inj p (atRoof ▸ lowRoof) maximal
  let rank (i : Nat) := if i = roof.height then 2 * threshold - 1 else 2 * i
  let move := Run.reindex id rank
  have levels : hs = rank ∘ h := by
    funext i
    by_cases eq : i = gapRun w p
    · subst i
      simpa [rank, atRoof] using level
    · have ne : h i ≠ roof.height := fun hit => eq (inj (hit.trans atRoof))
      simpa [rank, ne] using fixed i eq
  have redrawn : drawWord x hs = (drawWord x h).map move := by
    rw [levels]
    exact drawWord_reindex x h id rank
  have ord := same.drawingOrder order
  have valid := same.check order inj injective (fun {_ _} => stations) checked
  have keptDistinct (r : Run) (mem : r ∈ kept) : r.height ≠ roof.height := by
    have heights := heights_nodup_of_check checked
    rcases placement with ⟨drawn, _⟩ | ⟨drawn, _⟩
    · rw [drawn, List.map_append, List.map_cons] at heights
      exact (List.nodup_append.mp heights).2.2 _ (List.mem_map_of_mem mem) _ List.mem_cons_self
    · rw [drawn, List.map_append, List.map_cons] at heights
      have absent := (List.nodup_cons.mp (List.nodup_append.mp heights).2.1).1
      exact fun eq => absent (eq ▸ List.mem_map_of_mem mem)
  have roofRank : (move roof).height = 2 * threshold - 1 := ite_eq_left rfl
  have keptRank (r : Run) (mem : r ∈ kept) : (move r).height = 2 * r.height :=
    ite_eq_right (keptDistinct r mem)
  have removedRank (r : Run) (mem : r ∈ removed) : (move r).height = 2 * r.height :=
    ite_eq_right (ne_of_gt (lowRoof.trans_le (highRemoved r mem)))
  have movedLow (r : Run) (mem : r ∈ kept.map move) : r.height < (move roof).height := by
    obtain ⟨s, old, rfl⟩ := List.mem_map.mp mem
    have bound := lowKept s old
    rw [keptRank s old, roofRank]
    omega
  have aboveCap (r : Run) (mem : r ∈ removed) : (move roof).height < (move r).height := by
    have bound := highRemoved r mem
    rw [removedRank r mem, roofRank]
    omega
  have movedHigh (r : Run) (mem : r ∈ removed.map move) : (move roof).height < r.height := by
    obtain ⟨s, old, rfl⟩ := List.mem_map.mp mem
    exact aboveCap s old
  have unchanged (a : Run) (am : a = roof ∨ a ∈ removed) (b : Run) (bm : b = roof ∨ b ∈ removed) :
      (move a).height < (move b).height ↔ a.height < b.height := by
    rcases am with rfl | ha <;> rcases bm with rfl | hb
    · simp only [lt_self_iff_false]
    · exact iff_of_true (aboveCap b hb) (lowRoof.trans_le (highRemoved b hb))
    · exact iff_of_false (aboveCap a ha).not_gt (lowRoof.trans_le (highRemoved a ha)).not_gt
    · rw [removedRank a ha, removedRank b hb]
      omega
  have movedBlank {r : Run} (blank : r.marks = []) : (move r).marks = [] := by
    simp [move, Run.reindex, blank]
  have removedBlank (r : Run) (mem : r ∈ removed.map move) : r.marks = [] := by
    obtain ⟨s, old, rfl⟩ := List.mem_map.mp mem
    exact movedBlank (blankRemoved s old)
  have raisedLayout : ∃ layout : TunnelWallOrder first w.get, RespectsTunnelNesting layout x hs := by
    rcases placement with ⟨drawn, agrees, capAt, contacts⟩ | ⟨drawn, agrees, capAt, contacts⟩
    · have wordKept : word (kept.map move) = word kept := by
        have moves : kept.map move = kept.map (Run.reindex id (fun k => 2 * k)) := by
          apply List.map_congr_left
          intro r mem
          simp [move, Run.reindex, rank, keptDistinct r mem]
        have scaling : CoordinateOrder kept id (fun k => 2 * k) := ⟨fun _ _ => Iff.rfl, fun _ _ => by omega⟩
        rw [moves, scaling.word_reindex]
      have finalChain : MixedFinalRuns x hs := by
        refine ⟨kept.map move, move roof, removed.map move, p, ?_, by simpa using keptNe,
          by simpa using removedNe, ?_, ?_, by rwa [wordKept], contacts, ?_⟩
        · rw [redrawn, drawn, List.map_append, List.map_cons]
        · intro r mem
          rcases List.mem_cons.mp mem with rfl | later
          · exact movedBlank blankRoof
          · exact removedBlank _ later
        · intro a am b bm
          rcases List.mem_cons.mp bm with rfl | later
          · exact movedLow a am
          · exact (movedLow a am).trans (movedHigh b later)
        · exact agrees.map_heights (fun a am b bm => unchanged a (List.mem_cons.mp am) b (List.mem_cons.mp bm))
      exact finalChain.exists_layout (order := ord) (inj := injective) valid smaller first
    · have initialChain : MixedInitialRuns x hs := by
        refine ⟨removed.map move, move roof, kept.map move, p, ?_, by simpa using removedNe,
          by simpa using keptNe, ?_, ?_, by simpa using capAt, contacts, ?_⟩
        · rw [redrawn, drawn, List.map_append, List.map_cons]
        · intro r mem
          rcases List.mem_append.mp mem with later | last
          · exact removedBlank _ later
          · rw [List.mem_singleton.mp last]
            exact movedBlank blankRoof
        · intro a am b bm
          rcases List.mem_append.mp bm with earlier | atCap
          · exact (movedLow a am).trans (movedHigh b earlier)
          · rw [List.mem_singleton.mp atCap]
            exact movedLow a am
        · have atEnd {r : Run} (mem : r ∈ removed ++ [roof]) : r = roof ∨ r ∈ removed := by
            simpa only [List.mem_append, List.mem_singleton, or_comm] using mem
          simpa only [List.map_append, List.map_singleton] using
            agrees.map_heights (fun a am b bm => unchanged a (atEnd am) b (atEnd bm))
      exact initialChain.exists_layout (order := ord) (inj := injective) valid smaller first
  obtain ⟨layout, nested⟩ := raisedLayout
  exact ⟨layout, fun a b lt overlap => nested a b ((same.on_gap_overlap order overlap).mp lt) overlap⟩

theorem RaisableTerminalRunChain.exists_layout {w : List Junction} {x : WordPoint w → Nat}
    {h : RunIndex w → Nat} {order : WordDrawingOrder x h} {inj : Function.Injective h}
    (shape : RaisableTerminalRunChain x h)
    (stations : ∀ {a b}, IsStation w a → x a = x b → a = b)
    (checked : check (drawWord x h) = true)
    (smaller : ∀ v : List Junction, drawingSize v < drawingSize w → CompatibleDrawingOrders v)
    (first : Bool) : ∃ layout : TunnelWallOrder first w.get, RespectsTunnelNesting layout x h := by
  obtain ⟨kept, roof, removed, p, threshold, keptNe, removedNe, atRoof, lowRoof,
    blankRoof, blankRemoved, lowKept, highRemoved, maximal, placement⟩ := shape
  have mixed : RaisableMixedTerminalRuns x h := by
    refine ⟨kept, roof, removed, p, threshold, keptNe, removedNe, atRoof, lowRoof, blankRoof, blankRemoved,
      lowKept, highRemoved, maximal, ?_⟩
    rcases placement with ⟨drawn, rising, capAt, contacts⟩ | ⟨drawn, falling, capAt, contacts⟩
    · refine Or.inl ⟨drawn, ?_, capAt, contacts⟩
      have asc : (roof :: removed).Pairwise (fun a b => a.height < b.height) :=
        List.pairwise_cons.mpr ⟨fun r mem => lowRoof.trans_le (highRemoved r mem), rising⟩
      intro a b late ab _ i j k ia jb next
      have heightOrder := List.pairwise_iff_getElem.mp asc
      exact iff_of_true (heightOrder _ _ i.isLt j.isLt (by omega)) (heightOrder _ _ i.isLt k.isLt (by omega))
    · refine Or.inr ⟨drawn, ?_, capAt, contacts⟩
      have desc : (removed ++ [roof]).Pairwise (fun a b => b.height < a.height) := by
        refine List.pairwise_append.mpr ⟨falling, by simp, fun a am b bm => ?_⟩
        rw [List.mem_singleton.mp bm]
        exact lowRoof.trans_le (highRemoved a am)
      intro a b early ab _ i j k ia jb previous
      have heightOrder := List.pairwise_iff_getElem.mp desc
      exact iff_of_true (heightOrder _ _ i.isLt j.isLt (by omega)) (heightOrder _ _ k.isLt j.isLt (by omega))
  exact mixed.exists_layout (order := order) (inj := inj) (fun {_ _} => stations) checked smaller first

end MapFolding.ComponentAssembly
