import MapFolding.TerminalTurn
import MapFolding.TerminalWindow
import MapFolding.SeparatorInduction

/-! A spanning cap replaces two consecutive higher runs at an endpoint.
The replacement is shorter and preserves the nesting constraints on all retained gaps. -/

namespace MapFolding.TunnelWallOrder
open StackAssembly

variable {n : Nat} {first : Bool} {word : Fin (n + 2) → Junction}

/-- An exposed terminal page admits two enclosing tunnels joined by a
west turn followed by an east turn. Both enclose the retained order. -/
theorem exists_layout_after_terminal_west_east
    (base : TunnelWallOrder first (word ∘ Fin.castSucc ∘ Fin.castSucc))
    (exposed : base.TerminalPageExposed)
    (west : word (Fin.last n).castSucc = .west) (east : word (Fin.last (n + 1)) = .east) :
    ∃ full : TunnelWallOrder first word,
      (∀ a b : Wall n, full.wallRank (a.1, a.2.castSucc.castSucc) <
        full.wallRank (b.1, b.2.castSucc.castSucc) ↔ base.wallRank a < base.wallRank b) ∧
      (∀ p ≠ (Fin.last (n + 1)).castSucc,
        InsideTunnel (wallInterval full.wallRank p) (wallInterval full.wallRank (Fin.last (n + 1)).castSucc)) ∧
      (∀ p : Fin (n + 1), InsideTunnel (wallInterval full.wallRank p.castSucc.castSucc)
        (wallInterval full.wallRank (Fin.last (n + 2)))) := by
  obtain ⟨capped, firstOrder, outer⟩ := exists_enclosing_terminal_west_preserving_order
    (word := word ∘ Fin.castSucc) west base exposed
  obtain ⟨full, secondOrder, inner⟩ := exists_layout_after_terminal_turn (word := word) capped true east
  let roof := (Fin.last (n + 1)).castSucc
  have tipInside : InsideTunnel (wallInterval full.wallRank (Fin.last (n + 2)))
      (wallInterval full.wallRank roof) := by
    have step := full.step (Fin.last (n + 1))
    rw [east] at step
    exact step
  refine ⟨full, fun a b => (secondOrder (a.1, a.2.castSucc) (b.1, b.2.castSucc)).trans (firstOrder a b),
    ?_, fun p => (inner p.castSucc (Fin.castSucc_ne_last p)).mpr (outer _ (Fin.castSucc_ne_last p))⟩
  intro p ne
  induction p using Fin.lastCases with
  | last => exact tipInside
  | cast p =>
    have old : p ≠ Fin.last (n + 1) := fun eq => ne (congrArg Fin.castSucc eq)
    have contains := outer p old
    exact ⟨(secondOrder (false, Fin.last (n + 1)) (false, p)).mpr contains.1,
      (secondOrder (true, p) (true, Fin.last (n + 1))).mpr contains.2⟩

end MapFolding.TunnelWallOrder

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

private theorem drawingSize_append_west_east (v : List Junction) :
    drawingSize (v ++ [.west]) < drawingSize (v ++ [.west, .east]) := by
  simp [drawingSize, Junction.switchWalls]

/-- After the two highest final runs are removed, the remaining
endpoint can be exposed by a single spanning cap at a smaller size. -/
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
    (extreme : ∃ finish : WordPoint w, finish.val + 1 = w.length ∧
      ((∀ p : WordPoint w, p.val < finish.val → x p < x finish) ∨
        (∀ p : WordPoint w, p.val < finish.val → x finish < x p)))
    (smaller : ∀ v : List Junction, drawingSize v < drawingSize w → CompatibleDrawingOrders v)
    (first : Bool) :
    ∃ layout : TunnelWallOrder first w.get, RespectsTunnelNesting layout x h := by
  let v := word pre
  have valid := drawn ▸ checked
  have prefixValid : check pre = true := check_prefix_of_no_lower_overlap valid nonempty (by
    intro a am b bm lower
    rcases List.mem_cons.mp bm with rfl | bm
    · exact ((upper a am).trans low).not_gt lower |>.elim
    · obtain rfl := List.mem_singleton.mp bm
      exact (upper a am).not_gt lower |>.elim)
  have preRoof : word (pre ++ [roof]) = v ++ [.west] := by
    have atEnd := word_snoc_unmarked pre.dropLast (pre.getLast nonempty) roof roofEmpty
    have higher := (upper _ (List.getLast_mem nonempty)).trans low
    rwa [List.dropLast_append_getLast nonempty, ite_eq_right higher.not_gt] at atEnd
  have read : w = v ++ [.west, .east] := by
    have atEnd := word_snoc_unmarked pre roof tip tipEmpty
    rw [ite_eq_left low, preRoof, List.append_assoc] at atEnd
    exact (word_drawWord_of_order order).symm.trans ((congrArg word drawn).trans (by
      simpa only [List.append_assoc, List.singleton_append] using atEnd))
  have length : v.length + 2 = w.length := by simp [read]
  let embed (p : Gap v) : Gap w := ⟨p.val, by have := p.isLt; omega⟩
  let point (p : WordPoint v) : WordPoint w := ⟨p.val, by have := p.isLt; omega⟩
  obtain ⟨xs, hs, ord, inj', _, prefixDrawn⟩ := exists_indexed_drawing_of_check prefixValid
  have geom (p : Gap v) := indexed_prefix_geometry order inj ord inj' valid prefixValid drawn prefixDrawn
    p (embed p) rfl
  have onPoint (p : WordPoint v) : xs p = x (point p) := by
    induction p using Fin.lastCases with
    | last => exact (geom (Fin.last v.length)).2.2.2.2
    | cast p => exact (geom p).2.2.2.1
  have shortExtreme :
      (∀ p : WordPoint v, p ≠ Fin.last (v.length + 1) → xs p < xs (Fin.last (v.length + 1))) ∨
      (∀ p : WordPoint v, p ≠ Fin.last (v.length + 1) → xs (Fin.last (v.length + 1)) < xs p) := by
    obtain ⟨p, atEnd, outside⟩ := extreme
    have endpoint : point (Fin.last (v.length + 1)) = p := Fin.ext (by
      change v.length + 1 = p.val
      omega)
    have earlier (q : WordPoint v) (ne : q ≠ Fin.last (v.length + 1)) : (point q).val < p.val := by
      have neq : q.val ≠ v.length + 1 := fun eq => ne (Fin.ext eq)
      have bound := q.isLt
      change q.val < p.val
      omega
    exact outside.imp
      (fun lower q ne => by rw [onPoint, onPoint, endpoint]; exact lower (point q) (earlier q ne))
      (fun upper q ne => by rw [onPoint, onPoint, endpoint]; exact upper (point q) (earlier q ne))
  have cap : CutFreeDrawingOrders (v ++ [.west]) := by
    have solve := smaller (v ++ [.west]) (read.symm ▸ drawingSize_append_west_east v)
    exact fun xs hs ord inj station valid _ first => solve xs hs ord inj station valid first
  obtain ⟨base, nested, exposed⟩ := terminal_order_of_cut_free_cap cap ord inj' (prefixDrawn.symm ▸ prefixValid)
    first shortExtreme
  have letters (j : Fin v.length) : w.get (j.castSucc.castSucc.cast length) = v.get j := by
    change w[j.val] = v[j.val]
    rw [List.getElem_of_eq read, List.getElem_append_left j.isLt]
  let west : Fin w.length := ⟨v.length, by omega⟩
  have westLabel : w.get west = .west := by
    change w[v.length] = .west
    simp [List.getElem_of_eq read, List.getElem_append_right]
  have eastLabel : w.get (Fin.last (v.length + 1) |>.cast length) = .east := by
    change w[v.length + 1] = .east
    simp [List.getElem_of_eq read, List.getElem_append_right]
  have finish {m : Nat} (labels : Fin m → Junction) (len : v.length + 2 = m)
      (prefixWord : ∀ j : Fin v.length, labels (j.castSucc.castSucc.cast len) = v.get j)
      (west : labels ((Fin.last v.length).castSucc.cast len) = .west)
      (east : labels ((Fin.last (v.length + 1)).cast len) = .east) :
      let i (p : Gap v) : Fin (m + 1) := p.castSucc.castSucc.cast (congrArg (· + 1) len)
      let roof : Fin (m + 1) := (Fin.last (v.length + 1)).castSucc.cast (congrArg (· + 1) len)
      ∃ layout : TunnelWallOrder first labels,
        (∀ a b : Wall v.length, layout.wallRank (a.1, i a.2) < layout.wallRank (b.1, i b.2) ↔
          base.wallRank a < base.wallRank b) ∧
        (∀ p ≠ roof, InsideTunnel (wallInterval layout.wallRank p) (wallInterval layout.wallRank roof)) ∧
        ∀ p, InsideTunnel (wallInterval layout.wallRank (i p)) (wallInterval layout.wallRank (Fin.last m)) := by
    subst m
    simp only [Fin.cast_eq_self] at prefixWord west east ⊢
    have tags : labels ∘ Fin.castSucc ∘ Fin.castSucc = v.get := funext prefixWord
    let short : TunnelWallOrder first (labels ∘ Fin.castSucc ∘ Fin.castSucc) :=
      cast (congrArg (TunnelWallOrder first) tags.symm) base
    have castRanks {a b : Fin v.length → Junction} (eq : a = b)
        (layout : TunnelWallOrder first a) :
        (cast (congrArg (TunnelWallOrder first) eq) layout).wallRank = layout.wallRank := by
      cases eq
      rfl
    have ranks : short.wallRank = base.wallRank := castRanks tags.symm base
    have free : short.TerminalPageExposed := by
      unfold TunnelWallOrder.TerminalPageExposed at exposed ⊢
      simpa only [ranks, tags] using exposed
    obtain ⟨layout, compare, overAll, overPrefix⟩ := short.exists_layout_after_terminal_west_east free west east
    exact ⟨layout, by simpa only [ranks] using compare, overAll, overPrefix⟩
  obtain ⟨layout, compare, highCap, lowCap⟩ := finish w.get length letters westLabel eastLabel
  have pos : (Fin.last (v.length + 1)).castSucc.cast (congrArg (· + 1) length) = g :=
    Fin.ext (by change v.length + 1 = g.val; omega)
  rw [pos] at highCap
  let q : Gap w := Fin.last w.length
  have belowQ (p : Gap v) : h (gapRun w (embed p)) < tip.height := by
    obtain ⟨r, mem, level, _, _⟩ := drawWord_run_of_gap_of_order ord.gaps inj' p
    rw [← (geom p).1, ← level]
    exact upper _ (prefixDrawn ▸ mem)
  have lower (p : Gap w) (notRoof : p ≠ g) (notTip : p ≠ q) : ∃ i, embed i = p := by
    have lt := p.isLt
    have n1 : p.val ≠ w.length := fun eq => notTip (Fin.ext eq)
    have n2 : p.val ≠ v.length + 1 := fun eq => notRoof (Fin.ext (by omega))
    exact ⟨⟨p.val, by omega⟩, Fin.ext rfl⟩
  have cmp {p : Gap w} (ne : p ≠ g) : h (gapRun w p) < roof.height := by
    by_cases same : p = q
    · rwa [same, heightQ]
    · obtain ⟨i, rfl⟩ := lower p ne same
      exact (belowQ i).trans low
  refine ⟨layout, fun p r lt ov => ?_⟩
  by_cases top : r = g
  · exact top ▸ highCap p (fun eq => lt.ne (congrArg (h ∘ gapRun w) (eq.trans top.symm)))
  have pOld : p ≠ g := fun eq => (cmp top).not_gt (by rwa [eq, heightG] at lt)
  by_cases last : r = q
  · subst r
    obtain ⟨a, rfl⟩ := lower p pOld (fun eq => lt.ne (congrArg (h ∘ gapRun w) eq))
    exact lowCap a
  have pTip : p ≠ q := by
    intro eq
    obtain ⟨b, rfl⟩ := lower r top last
    exact (belowQ b).not_gt (by rwa [eq, heightQ] at lt)
  obtain ⟨a, rfl⟩ := lower p pOld pTip
  obtain ⟨b, rfl⟩ := lower r top last
  have inside := nested a b (by rwa [(geom a).1, (geom b).1]) (by
    unfold GapOverlap
    rwa [(geom a).2.1, (geom a).2.2.1, (geom b).2.1, (geom b).2.2.1])
  exact ⟨(compare (false,b) (false,a)).mpr inside.1, (compare (true,a) (true,b)).mpr inside.2⟩

/-- The highest gap and the next highest gap occupy two consecutive
columns at an endpoint. Removing them leaves an extreme endpoint. -/
def AdjacentCeilingsWithExtremePort {w : List Junction} (x : WordPoint w → Nat) (g q : Gap w) : Prop :=
  (g.val + 1 = w.length ∧ q = Fin.last w.length ∧
    ∃ finish : WordPoint w, finish.val + 1 = w.length ∧
      ((∀ p : WordPoint w, p.val < finish.val → x p < x finish) ∨
        (∀ p : WordPoint w, p.val < finish.val → x finish < x p))) ∨
  (g.val = 1 ∧ q = 0 ∧
    ∃ start : WordPoint w, start.val = 2 ∧
      ((∀ p : WordPoint w, start.val < p.val → x p < x start) ∨
        (∀ p : WordPoint w, start.val < p.val → x start < x p)))

/-- The adjacent pair at either endpoint can be replaced by one
spanning cap while the smaller drawing is ordered. -/
theorem AdjacentCeilingsWithExtremePort.exists_layout {w : List Junction}
    {x : WordPoint w → Nat} {h : RunIndex w → Nat} {g q : Gap w}
    (shape : AdjacentCeilingsWithExtremePort x g q)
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
      (extreme : ∃ finish : WordPoint v, finish.val + 1 = v.length ∧
        ((∀ p : WordPoint v, p.val < finish.val → xs p < xs finish) ∨
          (∀ p : WordPoint v, p.val < finish.val → xs finish < xs p)))
      (fits : drawingSize v = drawingSize w) :
      ∃ layout : TunnelWallOrder first v.get, RespectsTunnelNesting layout xs hs := by
    obtain ⟨pre,roof,tip,drawn,nonempty,roofEmpty,tipEmpty,heightG,heightQ,lower,upper⟩ :=
      two_higher_final_runs ord valid long before low below
    exact exists_layout_of_two_higher_final_runs ord inj' valid drawn nonempty roofEmpty tipEmpty
      before heightG heightQ lower upper extreme (fun v small => smaller v (small.trans_eq fits)) first
  rcases shape with ⟨before, rfl, extreme⟩ | ⟨one, rfl, start, atStart, beyond⟩
  · exact finalCase order inj checked long before low below extreme rfl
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
  have bounds (p : WordPoint w) : x p ≤ bound := by
    have edges (p : Gap w) : x p.castSucc ≤ bound ∧ x p.succ ≤ bound := by
      obtain ⟨_, left, right, _⟩ := gapData p
      change x (gapLeft w p) ≤ bound at left
      change x (gapRight w p) ≤ bound at right
      cases dir : goingRight w p.val <;> simpa only [gapLeft, gapRight, dir, Bool.false_eq_true,
        ite_false, ite_true, and_comm] using And.intro left right
    induction p using Fin.lastCases with
    | last => exact (edges (Fin.last w.length)).2
    | cast p => exact (edges p).1
  have extreme : ∃ finish : WordPoint v, finish.val + 1 = v.length ∧
      ((∀ p : WordPoint v, p.val < finish.val → xs p < xs finish) ∨
        (∀ p : WordPoint v, p.val < finish.val → xs finish < xs p)) := by
    refine ⟨points start, by rw [(pointData start).1, atStart, length]; omega, ?_⟩
    have after (p : WordPoint w) (lt : (points p).val < (points start).val) : start.val < p.val := by
      rw [(pointData p).1, (pointData start).1] at lt
      omega
    cases flip : mirror <;> rcases beyond with upper | lower
    · left
      intro p lt
      obtain ⟨p, rfl⟩ := points.surjective p
      simpa only [(pointData p).2, (pointData start).2, flip, Bool.false_eq_true, ite_false]
        using upper p (after p lt)
    · right
      intro p lt
      obtain ⟨p, rfl⟩ := points.surjective p
      simpa only [(pointData p).2, (pointData start).2, flip, Bool.false_eq_true, ite_false]
        using lower p (after p lt)
    · right
      intro p lt
      obtain ⟨p, rfl⟩ := points.surjective p
      have small := upper p (after p lt)
      have big := bounds start
      simp only [(pointData p).2, (pointData start).2, flip, ite_true]
      omega
    · left
      intro p lt
      obtain ⟨p, rfl⟩ := points.surjective p
      have small := lower p (after p lt)
      have big := bounds p
      simp only [(pointData p).2, (pointData start).2, flip, ite_true]
      omega
  have size : drawingSize v = drawingSize w := by
    rw [show v = reverseWord w from read]
    simp [drawingSize, reverseWord, List.countP_map, Function.comp_def]
  obtain ⟨layout, nested⟩ := finalCase ord inj' valid (length.symm ▸ long) before
    (by rwa [← terminal, levels, levels]) (by
      intro p notRoof notEnd
      obtain ⟨p, rfl⟩ := e.surjective p
      rw [← terminal, levels, levels]
      exact below p (fun eq => notRoof (congrArg e eq)) (fun eq => notEnd (eq ▸ terminal))) extreme size
  have overlaps := (reversed_gap_span_parity g e points bound mirror pointData gapData).2.2.2.2
  exact exists_layout_of_reversed_nesting read e index levels (fun a b => (overlaps a b).1.mpr)
    layout nested first

end MapFolding.ComponentAssembly
