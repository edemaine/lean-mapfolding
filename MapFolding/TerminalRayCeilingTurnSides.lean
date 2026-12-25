import MapFolding.TerminalRayCeilingSpanParity

namespace MapFolding.ComponentAssembly

open GluingCandidate RayDiagram RayDiagram.Segment RayFaceAccounting
  StackAssembly TunnelInsertion
open TerminalRayCeilingInternal

theorem TerminalRayCeilingInternal.height_eq_of_endpoint_marker
    {word : List Junction} {height : RunIndex word → Nat}
    {g : Gap word} {j : Fin word.length} (ray : (word.get j).switchWalls = true)
    (point : markerPoint j = g.castSucc ∨ markerPoint j = g.succ) :
    height (gapRun word g) = height (gapRun word j.castSucc) := by
  rcases point with left | right
  · have eq : j.succ = g := Fin.ext (congrArg (fun p : WordPoint word => p.val) left)
    rw [← eq, ← ray_same_run j ray]
  · have eq : j.castSucc = g := Fin.ext (Nat.add_right_cancel (congrArg (fun p : WordPoint word => p.val) right))
    rw [← eq]

/-- When the paths between the extreme gaps retain only turns,
the two ends of the whole span have opposite folded sides. -/
theorem Blocks.spanSidesOpposite_of_turns_between_extreme_gaps
    {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
    {first : Bool} (blocks : Blocks first x) {i : Fin (blocks.boundaries + 1)}
    {order : WordDrawingOrder x height} {injective : Function.Injective height}
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true)
    (top : ∀ a b : Gap word, blocks.index a = blocks.index b ↔
      topComponent checked (gapSegment order injective a) = topComponent checked (gapSegment order injective b))
    {g p q lo hi : Gap word} (gm : g ∈ blocks.columns i)
    (maximal : (gapSegment order injective g).IsTop)
    (pBounds : lo ≤ p ∧ p ≤ hi) (qBounds : lo ≤ q ∧ q ≤ hi)
    (pInside : (gapSegment order injective p).Within (gapSegment order injective g))
    (qInside : (gapSegment order injective q).Within (gapSegment order injective g))
    (pEdge : x (gapLeft word p) = (gapSegment order injective g).spanLeft)
    (qEdge : x (gapRight word q) = (gapSegment order injective g).spanRight)
    (turns : ∀ j, lo ≤ j.castSucc → j.succ ≤ hi →
      RetainedCut (blocks.columns i) j → (word.get j).switchWalls = false) :
    (gapSegment order injective g).SpanSidesOpposite := by
  let root : Segment.TopComponent (drawWord x height) := ⟨gapSegment order injective g,maximal⟩
  have member {s : Gap word} (under : (gapSegment order injective s).Within (gapSegment order injective g)) :
      s ∈ blocks.columns i :=
    blocks.mem_columns.mpr ((blocks.mem_columns.mp gm).trans ((top g s).mpr
      ((topComponent_eq_of_within checked (b := root) (Within.refl _)).trans
        (topComponent_eq_of_within checked (b := root) under).symm)))
  obtain ⟨_,phase⟩ := blocks.exists_right_end_parity_on_interval lo hi turns order injective stations checked
  have same := (phase p pBounds.1 pBounds.2 (member pInside)).trans
    (phase q qBounds.1 qBounds.2 (member qInside)).symm
  have rightParity (r : Gap word) : rightEndParity word r = ((gapRight word r).val + 1) % 2 := by
    cases dir : goingRight word r.val <;> simp [rightEndParity,gapRight,dir]
    omega
  have opposite (r : Gap word) : (gapLeft word r).val % 2 ≠ (gapRight word r).val % 2 := by
    cases dir : goingRight word r.val <;> simp [gapLeft,gapRight,dir] <;> omega
  intro a b atA atB
  have aParity := RayStationStack.coincident_point_parity order injective stations checked (atA.trans pEdge.symm)
  have bParity := RayStationStack.coincident_point_parity order injective stations checked (atB.trans qEdge.symm)
  rw [rightParity,rightParity] at same
  have diff := opposite p
  omega

/-- In a turn-only maximal component all right ends have the same
folded side, including those at the spatial extremes. -/
theorem Blocks.spanSidesOpposite_of_internal_turns
    {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
    {first : Bool} (blocks : Blocks first x) {i : Fin (blocks.boundaries + 1)}
    {order : WordDrawingOrder x height} {injective : Function.Injective height}
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true)
    (top : ∀ a b : Gap word, blocks.index a = blocks.index b ↔
      topComponent checked (gapSegment order injective a) = topComponent checked (gapSegment order injective b))
    {g : Gap word} (gm : g ∈ blocks.columns i)
    (maximal : (gapSegment order injective g).IsTop) (turns : blocks.InternalTurns i) :
    (gapSegment order injective g).SpanSidesOpposite := by
  let roof := gapSegment order injective g
  obtain ⟨p,pInside,pEdge⟩ := roof.spanLeft_attained
  obtain ⟨q,qInside,qEdge⟩ := roof.spanRight_attained
  obtain ⟨a,rfl⟩ := (gapSegment_bijective order injective).2 p
  obtain ⟨b,rfl⟩ := (gapSegment_bijective order injective).2 q
  exact blocks.spanSidesOpposite_of_turns_between_extreme_gaps stations checked top gm maximal
    ⟨Fin.zero_le a,Fin.le_last a⟩ ⟨Fin.zero_le b,Fin.le_last b⟩
    pInside qInside pEdge qEdge (fun j _ _ cut => turns j cut)

/-- On an uncovered terminal turn, the final endpoint fixes one span
end and the attaching lower component fixes the other. -/
theorem CeilingCut.spanSidesOpposite_of_final_turn
    {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
    (cut : CeilingCut x (Fin.last word.length))
    (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true)
    {j : Fin word.length} (last : j.succ = Fin.last word.length)
    (turn : (word.get j).switchWalls = false)
    (lower : LowerComponent (gapSegment order injective (Fin.last word.length)))
    (inside : lower.val.ofBelowHeight.Within (gapSegment order injective (Fin.last word.length)))
    (attaches : (gapSegment order injective j.castSucc).Within lower.val.ofBelowHeight)
    (color : ∀ p : WordPoint word,
      x p = (if goingRight word word.length then lower.val.spanLeft else lower.val.spanRight) →
      p.val % 2 = (markerPoint j).val % 2) :
    (gapSegment order injective (Fin.last word.length)).SpanSidesOpposite := by
  let g := Fin.last word.length
  have atStart : g.castSucc = markerPoint j := Fin.ext (congrArg Fin.val last).symm
  have flip := travel_reverses_at_turn turn
  change goingRight word j.succ.val = !goingRight word j.castSucc.val at flip
  rw [last] at flip
  change goingRight word word.length = !goingRight word j.castSucc.val at flip
  have side := cut.span_edge_at_final_endpoint order injective
  change (if goingRight word word.length then _ else _) at side
  have width := order.gaps j.castSucc
  have big := span_bounds attaches
  rw [(spans_ofBelowHeight lower.val).1,(spans_ofBelowHeight lower.val).2] at big
  change lower.val.spanLeft ≤ x (gapLeft word j.castSucc) ∧
    x (gapRight word j.castSucc) ≤ lower.val.spanRight at big
  have reach := span_edges_of_reaching_child checked lower inside
  intro a b atA atB
  cases dir : goingRight word word.length
  · have prior : goingRight word j.castSucc.val = true := by cases p : goingRight word j.castSucc.val <;> simp_all
    have side : (gapSegment order injective g).spanLeft = x g.succ := by simpa only [dir,ite_false,Bool.false_eq_true] using side
    have pEnd : x (gapRight word j.castSucc) = x (markerPoint j) := by
      simp only [gapRight,prior,ite_true,markerPoint]
      rfl
    have gEnd : (gapSegment order injective g).right = x (markerPoint j) := by
      change x (gapRight word g) = x (markerPoint j)
      simpa only [gapRight,show goingRight word g.val = false from dir,Bool.false_eq_true,ite_false] using congrArg x atStart
    have child := reach.2 ⟨big.1.trans_lt (width.trans_le (pEnd.trans gEnd.symm).le),
      gEnd.trans_le (pEnd ▸ big.2)⟩
    have aSide := RayStationStack.coincident_point_parity order injective stations checked (atA.trans side)
    have bSide := color b (by simpa only [dir,Bool.false_eq_true,ite_false] using atB.trans child)
    change a.val % 2 = (word.length + 1) % 2 at aSide
    change b.val % 2 = (j.val + 1) % 2 at bSide
    have idx : j.val + 1 = word.length := congrArg Fin.val last
    omega
  · have prior : goingRight word j.castSucc.val = false := by cases p : goingRight word j.castSucc.val <;> simp_all
    have side : (gapSegment order injective g).spanRight = x g.succ := by simpa only [dir,ite_true] using side
    have pEnd : x (gapLeft word j.castSucc) = x (markerPoint j) := by
      simp only [gapLeft,prior,Bool.false_eq_true,ite_false,markerPoint]
      rfl
    have gEnd : (gapSegment order injective g).left = x (markerPoint j) := by
      change x (gapLeft word g) = x (markerPoint j)
      simpa only [gapLeft,show goingRight word g.val = true from dir,ite_true] using congrArg x atStart
    have child := reach.1 ⟨(pEnd ▸ big.1).trans_eq gEnd.symm,
      (gEnd.trans pEnd.symm).trans_lt (width.trans_le big.2)⟩
    have aSide := color a (by simpa only [dir,ite_true] using atA.trans child)
    have bSide := RayStationStack.coincident_point_parity order injective stations checked (atB.trans side)
    change a.val % 2 = (j.val + 1) % 2 at aSide
    change b.val % 2 = (word.length + 1) % 2 at bSide
    have idx : j.val + 1 = word.length := congrArg Fin.val last
    omega

private theorem CeilingCut.spanSidesOpposite_of_final_turn_at_anchor
    {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
    (cut : CeilingCut x (Fin.last word.length))
    (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true)
    {j k : Fin word.length} (last : j.succ = Fin.last word.length)
    (turn : (word.get j).switchWalls = false) (before : k.succ = j.castSucc)
    (lower : LowerComponent (gapSegment order injective (Fin.last word.length)))
    (inside : lower.val.ofBelowHeight.Within (gapSegment order injective (Fin.last word.length)))
    (attaches : (gapSegment order injective j.castSucc).Within lower.val.ofBelowHeight)
    (anchor : (if goingRight word word.length then lower.val.spanRight else lower.val.spanLeft) =
      x (markerPoint k))
    (parity : lower.val.ofBelowHeight.SpanSidesOpposite) :
    (gapSegment order injective (Fin.last word.length)).SpanSidesOpposite := by
  apply cut.spanSidesOpposite_of_final_turn order injective stations checked last turn lower inside attaches
  intro p atP
  have rayStep : k.val + 1 = j.val := congrArg Fin.val before
  cases dir : goingRight word word.length
  · simp only [dir, Bool.false_eq_true, ite_false] at anchor atP
    have h := parity (markerPoint k) p (anchor.symm.trans (spans_ofBelowHeight lower.val).1.symm)
      (atP.trans (spans_ofBelowHeight lower.val).2.symm)
    change (k.val + 1) % 2 ≠ p.val % 2 at h
    change p.val % 2 = (j.val + 1) % 2
    omega
  · simp only [dir, ite_true] at anchor atP
    have h := parity p (markerPoint k) (atP.trans (spans_ofBelowHeight lower.val).1.symm)
      (anchor.symm.trans (spans_ofBelowHeight lower.val).2.symm)
    change p.val % 2 ≠ (k.val + 1) % 2 at h
    change p.val % 2 = (j.val + 1) % 2
    omega

/-- When the preceding ray is at the attaching child root, the
ray fixes the child's span edge nearest the roof's final endpoint. -/
private theorem final_turn_anchor_at_child_root
    {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
    {order : WordDrawingOrder x height} {injective : Function.Injective height}
    (checked : check (drawWord x height) = true)
    {j k : Fin word.length} (last : j.succ = Fin.last word.length)
    (turn : (word.get j).switchWalls = false) (before : k.succ = j.castSucc)
    (ray : (word.get k).switchWalls = true)
    (lower : LowerComponent (gapSegment order injective (Fin.last word.length)))
    (attaches : (gapSegment order injective j.castSucc) = lower.val.ofBelowHeight) :
    (if goingRight word word.length then lower.val.spanRight else lower.val.spanLeft) =
      x (markerPoint k) := by
  have flip := travel_reverses_at_turn turn
  change goingRight word j.succ.val = !goingRight word j.castSucc.val at flip
  rw [last] at flip
  change goingRight word word.length = !goingRight word j.castSucc.val at flip
  have rayAt : j.castSucc.castSucc = markerPoint k := Fin.ext (congrArg Fin.val before).symm
  have level : height (gapRun word j.castSucc) ≤ height (gapRun word k.castSucc) := by
    rw [← before,← ray_same_run k ray]
  have bounds := Segment.span_edges_of_endpoint_ray (g := j.castSucc) (order := order)
    (injective := injective) checked ray level
  cases dir : goingRight word word.length
  · have prior : goingRight word j.castSucc.val = true := by cases p : goingRight word j.castSucc.val <;> simp_all
    have atEdge : x (gapLeft word j.castSucc) = x (markerPoint k) := by
      simpa only [gapLeft,prior,ite_true] using congrArg x rayAt
    have edge := (bounds.1 atEdge).trans atEdge
    rwa [attaches,(spans_ofBelowHeight lower.val).1] at edge
  · have prior : goingRight word j.castSucc.val = false := by cases p : goingRight word j.castSucc.val <;> simp_all
    have atEdge : x (gapRight word j.castSucc) = x (markerPoint k) := by
      simpa only [gapRight,prior,Bool.false_eq_true,ite_false] using congrArg x rayAt
    have edge := (bounds.2 atEdge).trans atEdge
    rwa [attaches,(spans_ofBelowHeight lower.val).2] at edge

/-- A ray on the far side of the attaching gap anchors the span
parity if the attaching gap is the lower component's maximum. -/
theorem CeilingCut.spanSidesOpposite_of_final_turn_after_ray
    {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
    (cut : CeilingCut x (Fin.last word.length))
    (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true)
    {j k : Fin word.length} (last : j.succ = Fin.last word.length)
    (turn : (word.get j).switchWalls = false) (before : k.succ = j.castSucc)
    (ray : (word.get k).switchWalls = true)
    (lower : LowerComponent (gapSegment order injective (Fin.last word.length)))
    (inside : lower.val.ofBelowHeight.Within (gapSegment order injective (Fin.last word.length)))
    (attaches : (gapSegment order injective j.castSucc) = lower.val.ofBelowHeight)
    (parity : lower.val.ofBelowHeight.SpanSidesOpposite) :
    (gapSegment order injective (Fin.last word.length)).SpanSidesOpposite := by
  exact cut.spanSidesOpposite_of_final_turn_at_anchor order injective stations checked last turn before lower inside
    (attaches.symm ▸ Within.refl _) (final_turn_anchor_at_child_root checked last turn before ray lower attaches) parity

private theorem spanSidesOpposite_of_uncovered_final_run_at_anchor
    {pre : List Run} {r : Run}
    {x : WordPoint (RayDiagram.word (pre ++ [r])) → Nat}
    {height : RunIndex (RayDiagram.word (pre ++ [r])) → Nat}
    {order : WordDrawingOrder x height} {injective : Function.Injective height}
    (stations : ∀ {s t}, IsStation (RayDiagram.word (pre ++ [r])) s → x s = x t → s = t)
    (checked : check (drawWord x height) = true)
    (drawn : drawWord x height = pre ++ [r]) (nonempty : pre ≠ []) (unmarked : r.marks = [])
    (maximal : (gapSegment order injective (Fin.last _)).IsTop)
    (cut : CeilingCut x (Fin.last _))
    {j k : Fin (RayDiagram.word (pre ++ [r])).length} (last : j.succ = Fin.last _)
    (before : k.succ = j.castSucc)
    (lower : LowerComponent (gapSegment order injective (Fin.last _)))
    (inside : lower.val.ofBelowHeight.Within (gapSegment order injective (Fin.last _)))
    (attaches : (gapSegment order injective j.castSucc).Within lower.val.ofBelowHeight)
    (anchor : ((RayDiagram.word (pre ++ [r])).get j).switchWalls = false →
      (if goingRight (RayDiagram.word (pre ++ [r])) (RayDiagram.word (pre ++ [r])).length
        then lower.val.spanRight else lower.val.spanLeft) = x (markerPoint k))
    (smaller : ∀ w : List Junction, w.length < (RayDiagram.word (pre ++ [r])).length → CheckedSpanSides w) :
    (gapSegment order injective (Fin.last _)).SpanSidesOpposite := by
  let long := RayDiagram.word (pre ++ [r])
  let short := RayDiagram.word pre
  let ceiling := Fin.last long.length
  have whole : check (pre ++ [r]) = true := drawn ▸ checked
  have read := word_snoc_unmarked pre.dropLast (pre.getLast nonempty) r unmarked
  rw [List.dropLast_append_getLast nonempty] at read
  have length : long.length = short.length + 1 := by
    change (RayDiagram.word (pre ++ [r])).length = (RayDiagram.word pre).length + 1
    rw [read,List.length_append,List.length_singleton]
  have run : (Segment.ofColumn whole ceiling).run = r :=
    (Segment.ofColumn_first_of_final_run nonempty whole ceiling length).1
  have carry {rs ts : List Run} (eq : rs = ts) (s : Segment rs) :
      s.IsTop → (cast (congrArg Segment eq) s).IsTop := by
    cases eq
    exact id
  have eq : cast (congrArg Segment drawn) (gapSegment order injective ceiling) = Segment.ofColumn whole ceiling := by
    rw [CeilingCut.cast_gapSegment_eq_ofColumn order injective whole drawn ceiling]
    congr 1
  have isTop : (Segment.ofColumn whole ceiling).IsTop := eq ▸ carry drawn _ maximal
  have idx : j.val = short.length := by
    have loc : j.val + 1 = long.length := congrArg Fin.val last
    omega
  have letter : long[j.val]? = some (if r.height < (pre.getLast nonempty).height then Junction.east else Junction.west) := by
    rw [idx]
    change (RayDiagram.word (pre ++ [r]))[(RayDiagram.word pre).length]? = _
    rw [read,List.getElem?_append_right le_rfl]
    simp
  have turn : (long.get j).switchWalls = false := by
    have letter := Option.some.inj ((List.getElem?_eq_getElem j.isLt).symm.trans letter)
    change long.get j = _ at letter
    rw [letter]
    split <;> rfl
  have child := spanParity_of_lower_component_of_top_final_turn lower inside stations checked drawn whole
    nonempty unmarked isTop run (smaller short (by omega))
  exact cut.spanSidesOpposite_of_final_turn_at_anchor order injective stations checked last turn before
    lower inside attaches (anchor turn) child

/-- An empty cut and a ray on the lower attachment reduce the parity
of an uncovered final turn to the span parity before the turn. -/
theorem spanSidesOpposite_of_uncovered_final_run_after_ray
    {pre : List Run} {r : Run}
    {x : WordPoint (RayDiagram.word (pre ++ [r])) → Nat}
    {height : RunIndex (RayDiagram.word (pre ++ [r])) → Nat}
    {order : WordDrawingOrder x height} {injective : Function.Injective height}
    (stations : ∀ {s t}, IsStation (RayDiagram.word (pre ++ [r])) s → x s = x t → s = t)
    (checked : check (drawWord x height) = true)
    (drawn : drawWord x height = pre ++ [r]) (nonempty : pre ≠ []) (unmarked : r.marks = [])
    (maximal : (gapSegment order injective (Fin.last _)).IsTop)
    (cut : CeilingCut x (Fin.last _))
    {j k : Fin (RayDiagram.word (pre ++ [r])).length} (last : j.succ = Fin.last _)
    (before : k.succ = j.castSucc) (ray : ((RayDiagram.word (pre ++ [r])).get k).switchWalls = true)
    (lower : LowerComponent (gapSegment order injective (Fin.last _)))
    (inside : lower.val.ofBelowHeight.Within (gapSegment order injective (Fin.last _)))
    (attaches : gapSegment order injective j.castSucc = lower.val.ofBelowHeight)
    (smaller : ∀ w : List Junction, w.length < (RayDiagram.word (pre ++ [r])).length → CheckedSpanSides w) :
    (gapSegment order injective (Fin.last _)).SpanSidesOpposite := by
  exact spanSidesOpposite_of_uncovered_final_run_at_anchor stations checked drawn nonempty unmarked
    maximal cut last before lower inside (attaches.symm ▸ Within.refl _)
    (fun turn => final_turn_anchor_at_child_root checked last turn before ray lower attaches) smaller

/-- A ray before an uncovered final turn can be used as an anchor if
no gap below the ceiling passes through the ray abscissa. -/
structure FinalTurnAfterUnblockedRay {word : List Junction} (x : WordPoint word → Nat)
    (height : RunIndex word → Nat) where
  prefixRuns : List Run
  finalRun : Run
  drawn : drawWord x height = prefixRuns ++ [finalRun]
  nonempty : prefixRuns ≠ []
  unmarked : finalRun.marks = []
  cut : CeilingCut x (Fin.last word.length)
  turn : Fin word.length
  prior : Fin word.length
  atEnd : turn.succ = Fin.last word.length
  adjacent : prior.succ = turn.castSucc
  ray : (word.get prior).switchWalls = true
  pass : InGap x (markerPoint prior) (Fin.last word.length)
  noThrough : ∀ p, InGap x (markerPoint prior) p →
    height (gapRun word (Fin.last word.length)) ≤ height (gapRun word p)

theorem FinalTurnAfterUnblockedRay.spanSidesOpposite
    {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
    {order : WordDrawingOrder x height} {injective : Function.Injective height}
    (shape : FinalTurnAfterUnblockedRay x height)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true)
    (maximal : (gapSegment order injective (Fin.last word.length)).IsTop)
    (smaller : ∀ w : List Junction, w.length < word.length → CheckedSpanSides w) :
    (gapSegment order injective (Fin.last word.length)).SpanSidesOpposite := by
  obtain ⟨pre,r,drawn,nonempty,unmarked,cut,j,k,last,before,ray,pass,noThrough⟩ := shape
  have read := (word_drawWord_of_order order).symm.trans (congrArg RayDiagram.word drawn)
  subst word
  let word := RayDiagram.word (pre ++ [r])
  obtain ⟨left,right,rightEdge,leftEdge,atLeft,atRight,leftWithin,rightWithin⟩ :=
    lower_components_at_unblocked_ray order injective stations checked ray pass noThrough
  have heading : goingRight word k.val = goingRight word j.castSucc.val := by
    change goingRight word k.castSucc.val = goingRight word j.castSucc.val
    rw [← before]
    exact congrArg (fun r : RunIndex word => r.val % 2 == 0) (ray_same_run k ray)
  have flip (turn : (word.get j).switchWalls = false) :
      goingRight word word.length = !goingRight word k.val := by
    have eq := travel_reverses_at_turn turn
    change goingRight word j.succ.val = !goingRight word j.castSucc.val at eq
    rwa [last, ← heading] at eq
  cases dir : goingRight word k.val
  · have port : leftTunnelColumn word k = j.castSucc := by simp [leftTunnelColumn,dir,before]
    rw [port] at atLeft
    exact spanSidesOpposite_of_uncovered_final_run_at_anchor stations checked drawn nonempty unmarked
      maximal cut last before left leftWithin atLeft (fun turn => by
        rw [flip turn,dir]
        exact rightEdge) smaller
  · have port : rightTunnelColumn word k = j.castSucc := by simp [rightTunnelColumn,dir,before]
    rw [port] at atRight
    exact spanSidesOpposite_of_uncovered_final_run_at_anchor stations checked drawn nonempty unmarked
      maximal cut last before right rightWithin atRight (fun turn => by
        rw [flip turn,dir]
        exact leftEdge) smaller

/-- Data for an uncovered final turn whose attaching gap is bounded
by a ray on the side away from the turn. -/
structure FinalTurnAfterRay {word : List Junction} {x : WordPoint word → Nat}
    {height : RunIndex word → Nat} (order : WordDrawingOrder x height)
    (injective : Function.Injective height) where
  prefixRuns : List Run
  lastRun : Run
  drawing : drawWord x height = prefixRuns ++ [lastRun]
  nonempty : prefixRuns ≠ []
  unmarked : lastRun.marks = []
  cut : CeilingCut x (Fin.last word.length)
  turn : Fin word.length
  previous : Fin word.length
  atEnd : turn.succ = Fin.last word.length
  adjacent : previous.succ = turn.castSucc
  ray : (word.get previous).switchWalls = true
  lower : LowerComponent (gapSegment order injective (Fin.last word.length))
  inside : lower.val.ofBelowHeight.Within (gapSegment order injective (Fin.last word.length))
  attaches : gapSegment order injective turn.castSucc = lower.val.ofBelowHeight

theorem FinalTurnAfterRay.spanSidesOpposite
    {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
    {order : WordDrawingOrder x height} {injective : Function.Injective height}
    (shape : FinalTurnAfterRay order injective)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true)
    (maximal : (gapSegment order injective (Fin.last word.length)).IsTop)
    (shorter : ∀ w : List Junction, w.length < word.length → CheckedSpanSides w) :
    (gapSegment order injective (Fin.last word.length)).SpanSidesOpposite := by
  obtain ⟨pre,r,drawn,nonempty,unmarked,cut,j,k,last,before,ray,lower,inside,attaches⟩ := shape
  have read := (word_drawWord_of_order order).symm.trans (congrArg RayDiagram.word drawn)
  subst word
  exact spanSidesOpposite_of_uncovered_final_run_after_ray stations checked drawn nonempty unmarked
    maximal cut last before ray lower inside attaches shorter

set_option maxHeartbeats 600000 in
/-- An uncovered initial turn with a ray at the other end of its
attaching gap, which is maximal below the ceiling. -/
structure InitialTurnBeforeRay {word : List Junction} {x : WordPoint word → Nat}
    {height : RunIndex word → Nat} (order : WordDrawingOrder x height)
    (injective : Function.Injective height) where
  head : Run
  tail : List Run
  drawing : drawWord x height = head :: tail
  unmarked : head.marks = []
  uncovered : ¬ GapCovered x height (0 : Gap word)
  turn : Fin word.length
  next : Fin word.length
  atStart : turn.castSucc = 0
  adjacent : next.castSucc = turn.succ
  ray : (word.get next).switchWalls = true
  below : (gapSegment order injective turn.succ).height < (gapSegment order injective (0 : Gap word)).height
  inside : (gapSegment order injective turn.succ).Within (gapSegment order injective (0 : Gap word))
  attaches : ∀ q : Gap word,
    (gapSegment order injective turn.succ).Within (gapSegment order injective q) →
    (gapSegment order injective q).height < (gapSegment order injective (0 : Gap word)).height →
    gapSegment order injective turn.succ = gapSegment order injective q

/-- An uncovered initial turn followed by a ray with no lower through gap. -/
structure InitialTurnBeforeUnblockedRay {word : List Junction} (x : WordPoint word → Nat)
    (height : RunIndex word → Nat) where
  head : Run
  tail : List Run
  drawing : drawWord x height = head :: tail
  unmarked : head.marks = []
  uncovered : ¬ GapCovered x height (0 : Gap word)
  turn : Fin word.length
  next : Fin word.length
  atStart : turn.castSucc = 0
  adjacent : next.castSucc = turn.succ
  ray : (word.get next).switchWalls = true
  pass : InGap x (markerPoint next) (0 : Gap word)
  noThrough : ∀ p, InGap x (markerPoint next) p →
    height (gapRun word (0 : Gap word)) ≤ height (gapRun word p)

set_option maxHeartbeats 1000000 in
private theorem spanSidesOpposite_of_uncovered_initial_turn
    {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
    {order : WordDrawingOrder x height} {injective : Function.Injective height}
    {head : Run} {tail : List Run} (drawn : drawWord x height = head :: tail)
    (marksEmpty : head.marks = []) (uncoveredInitial : ¬ GapCovered x height (0 : Gap word))
    {turn next : Fin word.length} (first : turn.castSucc = 0) (adjacent : next.castSucc = turn.succ)
    (following : (word.get next).switchWalls = true)
    (anchor : (InGap x (markerPoint next) (0 : Gap word) ∧
      ∀ p, InGap x (markerPoint next) p → height (gapRun word (0 : Gap word)) ≤ height (gapRun word p)) ∨
      ((gapSegment order injective turn.succ).height < (gapSegment order injective (0 : Gap word)).height ∧
      (gapSegment order injective turn.succ).Within (gapSegment order injective (0 : Gap word)) ∧
      ∀ q : Gap word, (gapSegment order injective turn.succ).Within (gapSegment order injective q) →
        (gapSegment order injective q).height < (gapSegment order injective (0 : Gap word)).height →
        gapSegment order injective turn.succ = gapSegment order injective q))
    (checked : check (drawWord x height) = true)
    (maximal : (gapSegment order injective (0 : Gap word)).IsTop)
    (smaller : ∀ w : List Junction, w.length < word.length → CheckedSpanSides w) :
    (gapSegment order injective (0 : Gap word)).SpanSidesOpposite := by
  obtain ⟨pre,last,bound,mirror,xs,hs,ord,inj,e,points,valid,drawing,read,marks,idx,pointData,gapData⟩ :=
    exists_indexed_reversal_geometry order injective checked drawn
  let short := RayDiagram.word (pre ++ [last])
  let rev := gapSegment ord inj
  let g := Fin.last short.length
  have length : short.length = word.length := by rw [show short = reverseWord word from read,reverseWord_length]
  have atEnd : e 0 = g := Fin.ext ((idx 0).trans ((Nat.sub_zero _).trans length.symm))
  have unmarked := marks.mpr marksEmpty
  have nonempty : pre ≠ [] := by
    intro empty
    subst pre
    have zero : short.length = 0 := by simp [short,RayDiagram.word,unmarked]
    have positive := turn.isLt
    omega
  obtain ⟨top,sideTransport,_,_,geometry⟩ :=
    reversed_gap_span_parity (order := order) (ord := ord) (injective := injective) (inj := inj)
      0 e points bound mirror pointData gapData
  have revTop := atEnd ▸ top maximal
  have uncovered : ¬ GapCovered xs hs g := by
    rw [← atEnd]
    exact fun cover => uncoveredInitial ((gapCovered_iff_of_reversal_geometry order injective ord inj
      0 e bound mirror gapData).mp cover)
  let j := reverseIndex length turn
  let k := reverseIndex length next
  have ind (q : Gap word) : e q = reverseIndex (congrArg (·+1) length) q := by
    apply Fin.ext
    rw [idx,reverseIndex_val]
    omega
  have left (c : Fin word.length) : e c.castSucc = (reverseIndex length c).succ :=
    (ind _).trans (reverseIndex_castSucc length c)
  have right (c : Fin word.length) : e c.succ = (reverseIndex length c).castSucc :=
    (ind _).trans (reverseIndex_succ length c)
  have lastJ : j.succ = g := by
    change (reverseIndex length turn).succ = g
    rw [← left,first,atEnd]
  have before : k.succ = j.castSucc := by
    change (reverseIndex length next).succ = (reverseIndex length turn).castSucc
    rw [← left,← right,adjacent]
  have ray : (short.get k).switchWalls = true := by
    let index := k.val
    have kidx : index = word.length - (next.val + 1) := reverseIndex_val length next
    have insideWord : index < word.length := k.isLt.trans_eq length
    have readK : short[index]? = some (word.get next).reverseTurn := by
      rw [show short = reverseWord word from read,reverseWord,List.getElem?_map,List.getElem?_reverse insideWord,kidx]
      have original : word.length - 1 - (word.length - (next.val + 1)) = next.val := by
        have := next.isLt
        omega
      rw [original,List.getElem?_eq_getElem next.isLt]
      rfl
    have value : short.get k = (word.get next).reverseTurn :=
      Option.some.inj ((List.getElem?_eq_getElem k.isLt).symm.trans readK)
    rw [value,Junction.switchWalls_reverseTurn]
    exact following
  have stations : ∀ {s t}, IsStation short s → xs s = xs t → s = t :=
    drawWord_stations_separate_of_check ord valid
  obtain ⟨blocks,sameTop⟩ := exists_blocks false ord inj stations valid
  let i := blocks.index g
  have gm : g ∈ blocks.columns i := blocks.mem_columns.mpr rfl
  have highest {q : Gap short} (qm : q ∈ blocks.columns i) (ne : q ≠ g) :
      hs (gapRun short q) < hs (gapRun short g) := by
    have same := (sameTop q g).mp (blocks.mem_columns.mp qm).symm
    have within := within_topComponent valid (rev q)
    rw [same,← revTop _ (within_topComponent valid _)] at within
    have low := lt_of_le_of_ne within.height_le
      (fun eq => ne (gapSegment_injective ord inj (within.eq_of_height_eq valid eq)))
    simpa only [rev,Segment.height,gapSegment_height] using low
  obtain ⟨cut⟩ := blocks.exists_ceiling_cut_of_uncovered ord gm uncovered (fun _ => highest)
  have shortSmaller (w : List Junction) (len : w.length < short.length) :=
    smaller w (len.trans_eq length)
  apply sideTransport
  rw [atEnd]
  rcases anchor with ⟨pass,noThrough⟩ | ⟨below,inside,attaches⟩
  · have atMarker : points (markerPoint next) = markerPoint k := by
      apply Fin.ext
      rw [(pointData (markerPoint next)).1]
      change word.length + 1 - (next.val + 1) = k.val + 1
      have kidx : k.val = word.length - (next.val + 1) := reverseIndex_val length next
      have := next.isLt
      omega
    have pos := (pointData (markerPoint next)).2
    rw [atMarker] at pos
    have coordBound : x (markerPoint next) ≤ bound := by
      exact pass.2.le.trans (gapData 0).2.2.1
    have paths (q : Gap word) := inGap_iff_of_reversal_geometry order injective ord inj e bound mirror
      gapData pos coordBound q
    have through : InGap xs (markerPoint k) g := atEnd ▸ (paths 0).mpr pass
    have floor (p : Gap short) (passes : InGap xs (markerPoint k) p) :
        hs (gapRun short g) ≤ hs (gapRun short p) := by
      obtain ⟨q,rfl⟩ := e.surjective p
      have level (q : Gap word) : hs (gapRun short (e q)) = height (gapRun word q) := by
        simpa only [Segment.height,gapSegment_height] using (gapData q).1
      rw [← atEnd,level,level]
      exact noThrough q ((paths q).mp passes)
    let reversed : FinalTurnAfterUnblockedRay xs hs :=
      ⟨pre,last,drawing,nonempty,unmarked,cut,j,k,lastJ,before,ray,through,floor⟩
    exact reversed.spanSidesOpposite stations valid revTop shortSmaller
  · obtain ⟨lower,root,under⟩ := reversed_lower_component_at_root valid e atEnd
      (fun q => (gapData q).1) (fun a b => (geometry a b).2) below inside attaches
    have attPos : e turn.succ = j.castSucc := right _
    let reversed : FinalTurnAfterRay ord inj :=
      ⟨pre,last,drawing,nonempty,unmarked,cut,j,k,lastJ,before,ray,lower,under,attPos ▸ root⟩
    exact reversed.spanSidesOpposite stations valid revTop shortSmaller

/-- Reversal transfers the span parity of a ray-anchored final turn
to the corresponding initial turn. -/
theorem InitialTurnBeforeRay.spanSidesOpposite
    {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
    {order : WordDrawingOrder x height} {injective : Function.Injective height}
    (shape : InitialTurnBeforeRay order injective)
    (checked : check (drawWord x height) = true)
    (maximal : (gapSegment order injective (0 : Gap word)).IsTop)
    (smaller : ∀ w : List Junction, w.length < word.length → CheckedSpanSides w) :
    (gapSegment order injective (0 : Gap word)).SpanSidesOpposite := by
  exact spanSidesOpposite_of_uncovered_initial_turn shape.drawing shape.unmarked shape.uncovered
    shape.atStart shape.adjacent shape.ray (Or.inr ⟨shape.below,shape.inside,shape.attaches⟩)
    checked maximal smaller

theorem InitialTurnBeforeUnblockedRay.spanSidesOpposite
    {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
    {order : WordDrawingOrder x height} {injective : Function.Injective height}
    (shape : InitialTurnBeforeUnblockedRay x height)
    (checked : check (drawWord x height) = true)
    (maximal : (gapSegment order injective (0 : Gap word)).IsTop)
    (smaller : ∀ w : List Junction, w.length < word.length → CheckedSpanSides w) :
    (gapSegment order injective (0 : Gap word)).SpanSidesOpposite :=
  spanSidesOpposite_of_uncovered_initial_turn shape.drawing shape.unmarked shape.uncovered
    shape.atStart shape.adjacent shape.ray (Or.inl ⟨shape.pass,shape.noThrough⟩) checked maximal smaller

/-- Reading backwards reduces a marked or covered initial gap to the
corresponding final-gap parity proof on shorter words. -/
theorem spanSidesOpposite_of_initial_covered_or_marked
    {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
    (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (checked : check (drawWord x height) = true)
    {head : Run} {tail : List Run} (drawing : drawWord x height = head :: tail)
    (maximal : (gapSegment order injective (0 : Gap word)).IsTop)
    (initial : GapCovered x height (0 : Gap word) ∨ head.marks ≠ [])
    (smaller : ∀ w : List Junction, w.length < word.length → CheckedSpanSides w) :
    (gapSegment order injective (0 : Gap word)).SpanSidesOpposite := by
  obtain ⟨pre,last,bound,mirror,xs,hs,ord,inj,e,points,valid,output,read,marks,idx,pointData,gapData⟩ :=
    exists_indexed_reversal_geometry order injective checked drawing
  let short := RayDiagram.word (pre ++ [last])
  have length : short.length = word.length := by
    rw [show short = reverseWord word from read,reverseWord_length]
  have atEnd : e 0 = Fin.last short.length := by
    apply Fin.ext
    rw [idx]
    change word.length - 0 = short.length
    simpa only [Nat.sub_zero] using length.symm
  obtain ⟨root,transport,_,_,_⟩ := reversed_gap_span_parity (order := order) (ord := ord) (injective := injective)
    (inj := inj) 0 e points bound mirror pointData gapData
  have isTop := atEnd ▸ root maximal
  have shortSmaller (w : List Junction) (len : w.length < short.length) : CheckedSpanSides w :=
    smaller w (len.trans_eq length)
  have stations : ∀ {s t}, IsStation short s → xs s = xs t → s = t :=
    drawWord_stations_separate_of_check ord valid
  apply transport
  rw [atEnd]
  by_cases unmarked : last.marks = []
  · have covered := initial.resolve_right (by exact not_not.mpr (marks.mp unmarked))
    have revCovered := gapCovered_of_reversal_geometry order injective ord inj 0 e bound mirror gapData covered
    rw [atEnd] at revCovered
    by_cases prior : pre = []
    · subst pre
      have none : runNumber (RayDiagram.word ([] ++ [last])) (RayDiagram.word ([] ++ [last])).length = 0 := by
        simp [RayDiagram.word,unmarked,runNumber]
      exact checkedSpanSides_of_no_turn none xs hs ord inj valid _ isTop
    · exact spanSidesOpposite_of_covered_unmarked_final stations valid output prior unmarked isTop revCovered shortSmaller
  · have lastMark := List.dropLast_append_getLast unmarked
    obtain ⟨blocks,top⟩ := exists_blocks false ord inj stations valid
    let g := Fin.last short.length
    let i := blocks.index g
    have gm : g ∈ blocks.columns i := blocks.mem_columns.mpr rfl
    have highest {p : Gap short} (pm : p ∈ blocks.columns i) (ne : p ≠ g) :
        hs (gapRun short p) < hs (gapRun short g) := by
      have same := (top p g).mp (blocks.mem_columns.mp pm).symm
      have under := within_topComponent valid (gapSegment ord inj p)
      rw [same,← isTop _ (within_topComponent valid _)] at under
      have low := lt_of_le_of_ne under.height_le
        (fun eq => ne (gapSegment_injective ord inj (under.eq_of_height_eq valid eq)))
      simpa only [Segment.height,gapSegment_height] using low
    exact blocks.spanSidesOpposite_of_marked_final_gap stations valid top output lastMark.symm gm highest shortSmaller


end MapFolding.ComponentAssembly
