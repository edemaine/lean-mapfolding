import MapFolding.TerminalTurn
import MapFolding.TerminalWindow
import MapFolding.SeparatorInduction

/-! A spanning cap replaces two consecutive higher runs at an endpoint.
The replacement is shorter and preserves the nesting constraints on all retained gaps. -/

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
    (smaller : ∀ v : List Junction, drawingSize v < drawingSize w → CompatibleDrawingOrders v)
    (first : Bool) :
    ∃ layout : TunnelWallOrder first w.get, RespectsTunnelNesting layout x h := by
  let v := word pre
  let q := Fin.last w.length
  have valid := drawn ▸ checked
  have prefixValid : check pre = true := check_prefix_of_no_lower_overlap valid nonempty (by
    intro a am b bm lower
    rcases List.mem_cons.mp bm with rfl | bm
    · exact ((upper a am).trans low).not_gt lower |>.elim
    · obtain rfl := List.mem_singleton.mp bm
      exact (upper a am).not_gt lower |>.elim)
  have preRoof : word (pre ++ [roof]) = v ++ [.west] := by
    have atEnd := word_snoc_unmarked pre.dropLast (pre.getLast nonempty) roof roofEmpty
    rwa [List.dropLast_append_getLast nonempty,
      ite_eq_right ((upper _ (List.getLast_mem nonempty)).trans low).not_gt] at atEnd
  have read : w = v ++ [.west, .east] := by
    have atEnd := word_snoc_unmarked pre roof tip tipEmpty
    rw [ite_eq_left low, preRoof, List.append_assoc] at atEnd
    exact (word_drawWord_of_order order).symm.trans ((congrArg word drawn).trans (by
      simpa only [List.append_assoc, List.singleton_append] using atEnd))
  have width : v.length + 2 = w.length := by simp [read]
  let baseRuns := pre.map (Run.reindex Nat.succ id)
  obtain ⟨cap, repaired, capHeight, capMarks, capLeft, capRight⟩ := repairFinish_extends (pre := pre) (roof := roof)
  have shortValid : check (baseRuns ++ [cap]) = true :=
    repaired ▸ check_repairFinish_of_two_highest_last_runs valid roofEmpty upper low
  let short := word (baseRuns ++ [cap])
  have shortRead : short = v ++ [.west] := by
    change word (pre.map (Run.reindex Nat.succ id) ++ [cap]) = _
    rw [← repaired, word_repairFinish, preRoof]
  have len : short.length + 1 = w.length := by simp [shortRead, read]
  have shortSize : drawingSize short < drawingSize w := by
    rw [shortRead, read]
    simp [drawingSize, Junction.switchWalls]
  let into (p : Gap v) : Gap short := ⟨p.val, by simp [shortRead, Nat.lt_succ_of_lt p.isLt]⟩
  let embed (p : Gap short) : Gap w := p.castSucc.cast (congrArg (· + 1) len)
  let last := Fin.last short.length
  have atRoof : embed last = g := Fin.ext (by change short.length = g.val; omega)
  have lower (p : Gap w) (notRoof : p ≠ g) (notTip : p ≠ q) : ∃ i, embed (into i) = p := by
    have lt := p.isLt
    have n1 : p.val ≠ w.length := fun eq => notTip (Fin.ext eq)
    have n2 : p.val ≠ v.length + 1 := fun eq => notRoof (Fin.ext (by omega))
    exact ⟨⟨p.val, by omega⟩, Fin.ext rfl⟩
  obtain ⟨xs, hs, ord, inj', _, prefixDrawn⟩ := exists_indexed_drawing_of_check prefixValid
  obtain ⟨ys, ks, ord', inj'', station, newDrawn⟩ := exists_indexed_drawing_of_check shortValid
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
    have a := indexed_prefix_geometry order inj ord inj' valid prefixValid drawn prefixDrawn p (embed (into p)) rfl
    have b := indexed_prefix_geometry ord' inj'' scaledOrd inj' shortValid scaledValid newDrawn scaled p (into p) rfl
    exact ⟨b.1.symm.trans a.1, b.2.1.symm.trans (congrArg Nat.succ a.2.1),
      b.2.2.1.symm.trans (congrArg Nat.succ a.2.2.1)⟩
  have belowQ (p : Gap v) : h (gapRun w (embed (into p))) < tip.height := by
    obtain ⟨r, mem, level, _, _⟩ := drawWord_run_of_gap_of_order ord.gaps inj' p
    have old := indexed_prefix_geometry order inj ord inj' valid prefixValid drawn prefixDrawn p (embed (into p)) rfl
    rw [← old.1, ← level]
    exact upper _ (prefixDrawn ▸ mem)
  have capGeom : ks (gapRun short last) = cap.height ∧
      ys (gapLeft short last) = cap.left ∧ ys (gapRight short last) = cap.right := by
    let root := Segment.ofColumn shortValid last
    have capIdx : last.val = (word baseRuns).length + 1 := by
      have readScaled : word baseRuns = v := scaled ▸ word_drawWord_of_order scaledOrd
      simp [last, shortRead, readScaled]
    have rootRun : root.run = cap :=
      (Segment.ofColumn_first_of_final_run (by simp [baseRuns,nonempty]) shortValid last capIdx).1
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
  let data (runs : List Run) := runs.flatMap fun r => (r.points.zip r.points.tail).map (r.height, ·)
  have ledger : data pre ++ [(roof.height,roof.start,roof.finish),(tip.height,tip.start,tip.finish)] =
      (List.finRange (w.length + 1)).map (fun p : Gap w => (h (gapRun w p), x p.castSucc, x p.succ)) := by
    have eq := drawWord_traversalData order
    rw [drawn, List.flatMap_append] at eq
    simpa only [data, List.flatMap_cons, List.flatMap_nil, Run.points, roofEmpty, tipEmpty,
      List.map_nil, List.nil_append, List.tail_cons, List.zip_cons_cons, List.zip_nil_right,
      List.map_cons, List.singleton_append] using eq
  have dataLength : (data pre).length = v.length + 1 := by
    have len := congrArg List.length ledger
    simp only [List.length_append, List.length_cons, List.length_nil, List.length_map, List.length_finRange] at len
    omega
  have endpoints (p : Gap w) (r : Run) (i : Nat) (eq : p.val = (data pre).length + i)
      (select : ([(roof.height,roof.start,roof.finish),(tip.height,tip.start,tip.finish)])[i]? =
        some (r.height,r.start,r.finish)) :
      r.left = x (gapLeft w p) ∧ r.right = x (gapRight w p) := by
    have found := congrArg (fun us : List (Nat × Nat × Nat) => us[p.val]?) ledger
    have atP : (List.finRange (w.length + 1))[p.val]? = some p := by
      rw [List.getElem?_eq_getElem (by simpa using p.isLt)]
      exact congrArg some (Fin.ext (by simp))
    rw [List.getElem?_map, atP, Option.map_some, List.getElem?_append_right (by omega),
      eq, Nat.add_sub_cancel_left, select] at found
    have same := congrArg Prod.snd (Option.some.inj found)
    have left : r.start = x p.castSucc := congrArg Prod.fst same
    have right : r.finish = x p.succ := congrArg Prod.snd same
    have ordered := order.gaps p
    cases dir : goingRight w p.val <;>
      simp only [gapLeft, gapRight, dir, Bool.false_eq_true, ite_false, ite_true] at ordered ⊢
    · simp only [Run.left, Run.right, left, right, min_eq_right ordered.le, max_eq_left ordered.le, and_self]
    · simp only [Run.left, Run.right, left, right, min_eq_left ordered.le, max_eq_right ordered.le, and_self]
  have gEnds := endpoints g roof 0 (by omega) rfl
  have qEnds := endpoints q tip 1 (by change w.length = _; omega) rfl
  have qInG := final_run_span_within_of_between_heights valid nonempty upper low
  obtain ⟨base, nested⟩ := smaller short shortSize ys ks ord' inj'' (fun {_ _} => station) (newDrawn.symm ▸ shortValid) first
  have covers (i : Gap v) (r : Gap w) (isCap : r = g ∨ r = q)
      (overlap : GapOverlap x (embed (into i)) r) :
      InsideTunnel (wallInterval base.wallRank (into i)) (wallInterval base.wallRank last) := by
    have lt : ks (gapRun short (into i)) < ks (gapRun short last) := by
      rw [(geom i).1, capGeom.1, capHeight]
      exact (belowQ i).trans low
    apply nested _ _ lt
    have span : cap.left ≤ x (gapLeft w r) + 1 ∧ x (gapRight w r) + 1 ≤ cap.right := by
      rcases isCap with rfl | rfl
      · exact ⟨gEnds.1 ▸ capLeft,gEnds.2 ▸ capRight⟩
      · rw [← qEnds.1, ← qEnds.2]
        exact ⟨capLeft.trans (Nat.succ_le_succ qInG.1), (Nat.succ_le_succ qInG.2).trans capRight⟩
    unfold GapOverlap
    rw [(geom i).2.1, (geom i).2.2, capGeom.2.1, capGeom.2.2]
    exact ⟨(Nat.succ_lt_succ overlap.1).trans_le span.2, span.1.trans_lt (Nat.succ_lt_succ overlap.2)⟩
  have fullRead : w = short ++ [.east] := by simp [read, shortRead, List.append_assoc]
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
  refine ⟨layout, fun a b lt ov => ?_⟩
  by_cases bRoof : b = g
  · subst b
    by_cases aTip : a = q
    · exact aTip.symm ▸ atRoof ▸ tipInside
    · obtain ⟨p, rfl⟩ := lower a (fun eq => lt.ne (congrArg (h ∘ gapRun w) eq)) aTip
      have inside := covers p g (Or.inl rfl) ov
      rw [← atRoof]
      exact ⟨(comparison (false,last) (false,into p)).mpr inside.1,
        (comparison (true,into p) (true,last)).mpr inside.2⟩
  have aRoof : a ≠ g := by
    intro eq
    rw [eq,heightG] at lt
    by_cases end' : b = q
    · exact low.not_gt (lt.trans_eq ((congrArg (h ∘ gapRun w) end').trans heightQ))
    · obtain ⟨p, rfl⟩ := lower b bRoof end'
      exact ((belowQ p).trans low).not_gt lt
  by_cases bTip : b = q
  · subst b
    obtain ⟨p, rfl⟩ := lower a aRoof (fun eq => lt.ne (congrArg (h ∘ gapRun w) eq))
    exact insideTip (into p) (fun eq => aRoof ((congrArg embed eq).trans atRoof)) (covers p q (Or.inr rfl) ov)
  have aTip : a ≠ q := by
    intro eq
    obtain ⟨p, rfl⟩ := lower b bRoof bTip
    exact (belowQ p).not_gt (by rwa [eq,heightQ] at lt)
  obtain ⟨p, rfl⟩ := lower a aRoof aTip
  obtain ⟨r, rfl⟩ := lower b bRoof bTip
  have inside := nested (into p) (into r) (by rwa [(geom p).1,(geom r).1]) (by
    unfold GapOverlap
    rw [(geom p).2.1, (geom p).2.2, (geom r).2.1, (geom r).2.2]
    exact ⟨Nat.succ_lt_succ ov.1, Nat.succ_lt_succ ov.2⟩)
  exact ⟨(comparison (false,into r) (false,into p)).mpr inside.1,
    (comparison (true,into p) (true,into r)).mpr inside.2⟩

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
      before heightG heightQ lower upper (fun v small => smaller v (small.trans_eq fits)) first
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

end MapFolding.ComponentAssembly
