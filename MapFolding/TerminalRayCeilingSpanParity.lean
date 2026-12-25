import MapFolding.TerminalRayCeilingFinalRay

namespace MapFolding.ComponentAssembly

open GluingCandidate RayDiagram RayDiagram.Segment RayFaceAccounting
  StackAssembly TunnelInsertion
open TerminalRayCeilingInternal

private theorem clip_span_outer (b : Bool) {bound left edge : Nat}
    (_lineBound : 2 * left + 1 ≤ 2 * bound) (edgeBound : edge ≤ bound)
    (side : if b then 2 * edge ≤ 2 * left + 1 else 2 * left + 1 ≤ 2 * edge) :
    min (if b then 2 * left + 1 else 2 * bound) (max (if b then 0 else 2 * left + 1) (2 * edge)) =
      2 * edge := by
  cases b <;> simp at side ⊢ <;> omega

private theorem clip_span_inner (b : Bool) {bound left point : Nat}
    (_lineBound : 2 * left + 1 ≤ 2 * bound) (_pointBound : point ≤ bound)
    (side : if b then left < point else point ≤ left) :
    min (if b then 2 * left + 1 else 2 * bound) (max (if b then 0 else 2 * left + 1) (2 * point)) =
      2 * left + 1 := by
  cases b <;> simp at side ⊢ <;> omega

private theorem clip_inside_span (b : Bool) {bound left edge point : Nat}
    (_lineBound : 2 * left + 1 ≤ 2 * bound) (edgeBound : edge ≤ bound)
    (side : if b then 2 * edge ≤ 2 * left + 1 else 2 * left + 1 ≤ 2 * edge)
    (inside : if b then edge ≤ point else point ≤ edge) (_pointBound : point ≤ bound) :
    let t := min (if b then 2 * left + 1 else 2 * bound) (max (if b then 0 else 2 * left + 1) (2 * point))
    min (2 * edge) (2 * left + 1) ≤ t ∧ t ≤ max (2 * edge) (2 * left + 1) := by
  cases b <;> simp at side inside ⊢ <;> omega

set_option maxHeartbeats 1100000 in
/-- The extreme on one side of an empty cut has the opposite parity
to the ceiling point on the other side. The clipped half provides the
comparison with its new endpoint on the cut. -/
theorem CeilingCut.span_half_parity_of_shorter
    {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat} {g : Gap word}
    (cut : CeilingCut x g)
    (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true)
    (maximal : (gapSegment order injective g).IsTop)
    {bound : Nat} (within : ∀ p, x p ≤ bound) (b : Bool)
    (smaller : CheckedSpanSides (RayDiagram.word (cut.normalizedSlice height bound b)))
    (p : WordPoint word)
    (extreme : x p = if b then (gapSegment order injective g).spanLeft
      else (gapSegment order injective g).spanRight) :
    p.val % 2 ≠ (if b then gapRight word g else gapLeft word g).val % 2 := by
  let short := RayDiagram.word (cut.normalizedSlice height bound b)
  let interval := cut.normalizedSliceInterval order injective checked within b
  let seg := gapSegment order injective
  let roof := seg g
  let edge := if b then roof.spanLeft else roof.spanRight
  let point (side : Bool) (q : Gap word) :=
    if side then gapLeft word q else gapRight word q
  have attained : ∃ q : Gap word, (seg q).Within roof ∧ x (point b q) = edge := by
    cases b
    · obtain ⟨s, under, atS⟩ := roof.spanRight_attained
      obtain ⟨q, rfl⟩ := (gapSegment_bijective order injective).2 s
      exact ⟨q,under,atS⟩
    · obtain ⟨s, under, atS⟩ := roof.spanLeft_attained
      obtain ⟨q, rfl⟩ := (gapSegment_bijective order injective).2 s
      exact ⟨q,under,atS⟩
  obtain ⟨q,qBelow,atQ⟩ := attained
  have retained (u : Gap word) (kept : u = g ∨
      if b then x (gapRight word u) ≤ cut.left else cut.left < x (gapLeft word u)) :
      ∃ a : Gap short, interval.gap a = u := by
    apply interval.mem_columns.mp
    apply (cut.normalizedSliceInterval_mem order injective checked within b u).mpr
    rcases kept with rfl | cutSide
    · split <;> exact le_rfl
    · have head := cut.word_point_le_iff order u.castSucc
      have tail := cut.word_point_le_iff order u.succ
      change (x u.castSucc ≤ cut.left ↔ if goingRight word g.val then u.val ≤ g.val else g.val < u.val) at head
      change (x u.succ ≤ cut.left ↔ if goingRight word g.val then u.val + 1 ≤ g.val else g.val < u.val+1) at tail
      cases b <;> cases dir : goingRight word g.val <;> cases travel : goingRight word u.val <;>
        simp [dir,travel,gapLeft,gapRight] at cutSide head tail ⊢ <;> omega
  obtain ⟨a,atA⟩ := retained q (by
    by_cases equal : q = g
    · exact Or.inl equal
    · apply Or.inr
      have outside := cut.excludes q equal
      have roofBounds := span_bounds (Within.refl roof)
      cases b
      · change cut.left < x (gapLeft word q)
        exact outside.resolve_left (fun lo => cut.inside.2.not_ge (roofBounds.2.trans_eq atQ.symm |>.trans lo))
      · change x (gapRight word q) ≤ cut.left
        exact outside.resolve_right (fun hi => hi.not_ge (atQ.trans_le (roofBounds.1.trans cut.inside.1))))
  obtain ⟨r,atR⟩ := retained g (Or.inl rfl)
  obtain ⟨xs,hs,ord,inj,_,valid,related,_,_,forward,coords⟩ :=
    cut.exists_normalizedSlice_geometry_with_endpoints order injective checked within b
  let nh := gapSegment ord inj
  have rootTop : (nh r).IsTop := by
    intro s rel
    obtain ⟨u,rfl⟩ := (gapSegment_bijective ord inj).2 s
    have rel := (related r u).mp rel
    rw [atR] at rel
    have eq := (gapSegment_bijective order injective).1 (maximal _ rel)
    exact congrArg nh (interval.gapEmbedding.injective (atR.trans eq))
  have atRoot : (nh a).Within (nh r) := (related a r).mpr (by rw [atA,atR]; exact qBelow)
  let window := cut.doubledWindow bound b
  let transform (t : Nat) := if forward then t else 2 * bound - t
  let clip (t : Nat) := min window.2 (max window.1 (2*t))
  let slot (side : Bool) (u : Gap short) : WordPoint short :=
    if side = goingRight word (interval.gap u).val then u.castSucc else u.succ
  have coordinate (side : Bool) (u : Gap short) :
      xs (slot side u) = transform (clip (x (point side (interval.gap u)))) := by
    obtain ⟨before,after⟩ := coords u
    cases side <;> cases travel : goingRight word (interval.gap u).val <;>
      first | simpa [slot,point,travel,gapLeft,gapRight,transform,clip,window] using before |
        simpa [slot,point,travel,gapLeft,gapRight,transform,clip,window] using after
  have index (side : Bool) (u : Gap short) :
      (point side (interval.gap u)).val = interval.start + (slot side u).val := by
    cases side <;> cases dir : goingRight word (interval.gap u).val <;>
      simp [point,slot,gapLeft,gapRight,dir] <;>
      simp [JunctionInterval.gap,Nat.add_assoc]
  let outer := slot b a
  let inner := slot (!b) r
  let line := 2 * cut.left + 1
  have lineBound : line ≤ 2 * bound := by
    have top := (cut.inside.2.trans_le (within (gapRight word g)))
    omega
  have edgeBound : edge ≤ bound := by rw [← atQ]; exact within _
  have edgeSide : if b then 2 * edge ≤ line else line ≤ 2 * edge := by
    have roofBounds := span_bounds (Within.refl roof)
    cases b
    · have start : x (gapRight word g) ≤ edge := roofBounds.2
      have cut := cut.inside.2
      change line ≤ 2 * edge
      omega
    · have finish : edge ≤ x (gapLeft word g) := roofBounds.1
      have cut := cut.inside.1
      change 2 * edge ≤ line
      omega
  have minWindow : window.1 = (if b then 0 else line) := by cases b <;> rfl
  have maxWindow : window.2 = (if b then line else 2 * bound) := by cases b <;> rfl
  have clipOuter : clip edge = 2 * edge := by
    simpa only [clip,minWindow,maxWindow] using clip_span_outer b lineBound edgeBound edgeSide
  have innerSide : if b then cut.left < x (point (!b) g) else x (point (!b) g) ≤ cut.left := by
    by_cases side : b = true
    · simpa [side,point] using cut.inside.2
    · have side : b = false := Bool.eq_false_iff.mpr side
      simpa [side,point] using cut.inside.1
  have clipInner : clip (x (point (!b) g)) = line := by
    simpa only [clip,minWindow,maxWindow] using clip_span_inner b lineBound (within _) innerSide
  have aAt : xs outer = transform (2 * edge) := by
    rw [show xs outer = _ from coordinate b a, atA, atQ, clipOuter]
  have rAt : xs inner = transform line := by
    rw [show xs inner = _ from coordinate (!b) r, atR, clipInner]
  have clippedBounds (u : Gap short) (kept : (nh u).Within (nh r)) (side : Bool) :
      min (2 * edge) line ≤ clip (x (point side (interval.gap u))) ∧
        clip (x (point side (interval.gap u))) ≤ max (2 * edge) line := by
    have original := (related u r).mp kept
    rw [atR] at original
    have h := span_bounds original
    have wide := (order.gaps (interval.gap u)).le
    change roof.spanLeft ≤ x (gapLeft word (interval.gap u)) ∧
      x (gapRight word (interval.gap u)) ≤ roof.spanRight at h
    have bounds : x (gapLeft word (interval.gap u)) ≤ x (point side (interval.gap u)) ∧
        x (point side (interval.gap u)) ≤ x (gapRight word (interval.gap u)) := by
      cases side
      · exact ⟨wide,le_rfl⟩
      · exact ⟨le_rfl,wide⟩
    have pointSide : if b then edge ≤ x (point side (interval.gap u))
        else x (point side (interval.gap u)) ≤ edge := by
      by_cases hb : b = true
      · simpa [edge,hb] using h.1.trans bounds.1
      · have hb : b = false := Bool.eq_false_iff.mpr hb
        simpa [edge,hb] using bounds.2.trans h.2
    simpa only [clip,minWindow,maxWindow] using
      clip_inside_span b lineBound edgeBound edgeSide pointSide (within _)
  have pointBounds (u : Gap short) (kept : (nh u).Within (nh r)) (side : Bool) :
      min (xs outer) (xs inner) ≤ xs (slot side u) ∧ xs (slot side u) ≤ max (xs outer) (xs inner) := by
    rw [aAt,rAt,coordinate]
    have bnd := clippedBounds u kept side
    have left := (Nat.min_le_left (2*edge) line).trans (Nat.le_max_left (2*edge) line)
    cases direction : forward
    · simp only [transform,direction, Bool.false_eq_true, ↓reduceIte]
      omega
    · simp only [transform,direction, ↓reduceIte]
      exact bnd
  have allBounds (s : Segment (drawWord xs hs)) (under : s.Within (nh r)) :
      min (xs outer) (xs inner) ≤ s.left ∧ s.right ≤ max (xs outer) (xs inner) := by
    obtain ⟨u,rfl⟩ := (gapSegment_bijective ord inj).2 s
    have low := pointBounds u under true
    have high := pointBounds u under false
    change min (xs outer) (xs inner) ≤ xs (gapLeft short u) ∧
      xs (gapRight short u) ≤ max (xs outer) (xs inner)
    cases hd : goingRight short u.val <;>
      cases hd' : goingRight word (interval.gap u).val <;>
      simp [gapLeft,gapRight,slot,hd,hd'] at low high ⊢ <;>
      exact ⟨by first | exact low.1 | exact high.1, by first | exact low.2 | exact high.2⟩
  have localBound (u : Gap short) (under : (nh u).Within (nh r)) (side : Bool) :
      (nh r).spanLeft ≤ xs (slot side u) ∧ xs (slot side u) ≤ (nh r).spanRight := by
    have limits := span_bounds under
    have wide := (ord.gaps u).le
    change xs (gapLeft short u) ≤ xs (gapRight short u) at wide
    change (nh r).spanLeft ≤ xs (gapLeft short u) ∧
      xs (gapRight short u) ≤ (nh r).spanRight at limits
    have both : ((nh r).spanLeft ≤ xs u.castSucc ∧ xs u.castSucc ≤ (nh r).spanRight) ∧
        ((nh r).spanLeft ≤ xs u.succ ∧ xs u.succ ≤ (nh r).spanRight) := by
      cases hd : goingRight short u.val <;> simp [gapLeft,gapRight,hd] at wide limits
      · exact ⟨⟨limits.1.trans wide,limits.2⟩,⟨limits.1,wide.trans limits.2⟩⟩
      · exact ⟨⟨limits.1,wide.trans limits.2⟩,⟨limits.1.trans wide,limits.2⟩⟩
    unfold slot
    split
    · exact both.1
    · exact both.2
  have rootLeft : (nh r).spanLeft = min (xs outer) (xs inner) := by
    apply le_antisymm (le_min (localBound a atRoot b).1 (localBound r (Within.refl _) (!b)).1)
    obtain ⟨s,under,atS⟩ := (nh r).spanLeft_attained
    exact (allBounds s under).1.trans_eq atS
  have rootRight : (nh r).spanRight = max (xs outer) (xs inner) := by
    apply le_antisymm _ (max_le (localBound a atRoot b).2 (localBound r (Within.refl _) (!b)).2)
    obtain ⟨s,under,atS⟩ := (nh r).spanRight_attained
    exact atS.symm.trans_le (allBounds s under).2
  have opposites : outer.val % 2 ≠ inner.val % 2 := by
    have parity := smaller xs hs ord inj valid r rootTop
    change ∀ p q : WordPoint short, xs p = (nh r).spanLeft → xs q = (nh r).spanRight →
      p.val % 2 ≠ q.val % 2 at parity
    rw [rootLeft,rootRight] at parity
    rcases le_total (xs outer) (xs inner) with le | le
    · exact parity outer inner (Nat.min_eq_left le).symm (Nat.max_eq_right le).symm
    · exact (parity inner outer (Nat.min_eq_right le).symm (Nat.max_eq_left le).symm).symm
  have sameSide := RayStationStack.coincident_point_parity order injective stations checked
    (extreme.trans atQ.symm)
  have aIndex := index b a
  rw [atA] at aIndex
  have rIndex := index (!b) r
  rw [atR] at rIndex
  change p.val % 2 = (point b q).val % 2 at sameSide
  change (point b q).val = interval.start + outer.val at aIndex
  change (point (!b) g).val = interval.start + inner.val at rIndex
  have oppositePoint : point (!b) g = (if b then gapRight word g else gapLeft word g) := by
    cases b <;> rfl
  rw [oppositePoint] at rIndex
  omega

set_option maxHeartbeats 450000 in
/-- Parities of both normalized halves determine the parity of the
original span in a cut crossed only by its ceiling. -/
theorem CeilingCut.spanSidesOpposite_of_shorter_halves
    {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat} {g : Gap word}
    (cut : CeilingCut x g)
    (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true)
    (maximal : (gapSegment order injective g).IsTop)
    {bound : Nat} (within : ∀ p, x p ≤ bound)
    (smaller : ∀ b, CheckedSpanSides (RayDiagram.word (cut.normalizedSlice height bound b))) :
    (gapSegment order injective g).SpanSidesOpposite := by
  intro a b lo hi
  have left := cut.span_half_parity_of_shorter order injective stations checked maximal within
    true (smaller true) a lo
  have right := cut.span_half_parity_of_shorter order injective stations checked maximal within
    false (smaller false) b hi
  change a.val % 2 ≠ (gapRight word g).val % 2 at left
  change b.val % 2 ≠ (gapLeft word g).val % 2 at right
  have endpoints : (gapLeft word g).val % 2 ≠ (gapRight word g).val % 2 := by
    cases dir : goingRight word g.val <;> simp [gapLeft,gapRight,dir] <;> omega
  omega

/-- A prefix carrying exactly the gaps of the component and the order
of their endpoints also carries the span's folded sides. -/
theorem spanSidesOpposite_of_prefix_projection
    {word short : List Junction} {x : WordPoint word → Nat} {xs : WordPoint short → Nat}
    {height : RunIndex word → Nat} {hs : RunIndex short → Nat}
    {order : WordDrawingOrder x height} {ord : WordDrawingOrder xs hs}
    {injective : Function.Injective height} {inj : Function.Injective hs}
    {old : Segment (drawWord x height)} (root : Segment.TopComponent (drawWord xs hs))
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true) (valid : check (drawWord xs hs) = true)
    (isPrefix : short <+: word) (span : CheckedSpanSides short)
    (index : Gap short → Gap word) (sameIndex : ∀ q, (index q).val = q.val)
    (lifts : ∀ q : Gap word, (gapSegment order injective q).Within old → ∃ p, index p = q)
    (membership : ∀ q : Gap short, (gapSegment ord inj q).Within root.val ↔
      (gapSegment order injective (index q)).Within old)
    (f : Nat → Nat) (mono : Monotone f)
    (coordinates : ∀ q : Gap short, (gapSegment order injective (index q)).Within old →
      (gapSegment ord inj q).left = f (gapSegment order injective (index q)).left ∧
      (gapSegment ord inj q).right = f (gapSegment order injective (index q)).right) :
    old.SpanSidesOpposite := by
  let seg := gapSegment order injective
  let small := gapSegment ord inj
  have bracket (s : Segment (drawWord xs hs)) (under : s.Within root.val) :
      f old.spanLeft ≤ s.left ∧ s.right ≤ f old.spanRight := by
    obtain ⟨q,rfl⟩ := (gapSegment_bijective ord inj).2 s
    have carried := (membership q).mp under
    have sides := span_bounds carried
    obtain ⟨left,right⟩ := coordinates q carried
    exact ⟨left ▸ mono sides.1,right ▸ mono sides.2⟩
  obtain ⟨leftGap,leftInside,leftAt⟩ := old.spanLeft_attained
  obtain ⟨rightGap,rightInside,rightAt⟩ := old.spanRight_attained
  obtain ⟨l,rfl⟩ := (gapSegment_bijective order injective).2 leftGap
  obtain ⟨r,rfl⟩ := (gapSegment_bijective order injective).2 rightGap
  obtain ⟨a,atA⟩ := lifts l leftInside
  obtain ⟨b,atB⟩ := lifts r rightInside
  have aMem := atA.symm ▸ leftInside
  have bMem := atB.symm ▸ rightInside
  have aEnd : (small a).left = f old.spanLeft := by rw [(coordinates a aMem).1,atA,leftAt]
  have bEnd : (small b).right = f old.spanRight := by rw [(coordinates b bMem).2,atB,rightAt]
  have leftSpan : root.val.spanLeft = (small a).left := by
    apply le_antisymm (span_bounds ((membership a).mpr aMem)).1
    obtain ⟨s,under,eq⟩ := root.val.spanLeft_attained
    exact aEnd.trans_le ((bracket s under).1.trans_eq eq)
  have rightSpan : root.val.spanRight = (small b).right := by
    apply le_antisymm _ (span_bounds ((membership b).mpr bMem)).2
    obtain ⟨s,under,eq⟩ := root.val.spanRight_attained
    exact eq.symm.trans_le ((bracket s under).2.trans_eq bEnd.symm)
  obtain ⟨g,rootGap⟩ := (gapSegment_bijective ord inj).2 root.val
  have gTop : (gapSegment ord inj g).IsTop := rootGap.symm ▸ root.property
  have shortParity := span xs hs ord inj valid g gTop (gapLeft short a) (gapRight short b)
    (((congrArg Segment.spanLeft rootGap).trans leftSpan).symm)
    (((congrArg Segment.spanRight rootGap).trans rightSpan).symm)
  obtain ⟨suffix,read⟩ := isPrefix
  have heading (q : Gap short) : goingRight word (index q).val = goingRight short q.val := by
    rw [sameIndex,← read]
    simp only [goingRight,List.take_append_of_le_length (Nat.le_of_lt_succ q.isLt)]
  have leftParity : (gapLeft word l).val % 2 = (gapLeft short a).val % 2 := by
    rw [← atA]
    simp only [gapLeft,heading]
    split <;> simp only [Fin.val_succ,Fin.val_castSucc,sameIndex]
  have rightParity : (gapRight word r).val % 2 = (gapRight short b).val % 2 := by
    rw [← atB]
    simp only [gapRight,heading]
    split <;> simp only [Fin.val_succ,Fin.val_castSucc,sameIndex]
  intro xL xR left right
  have equalLeft : x xL = x (gapLeft word l) := left.trans leftAt.symm
  have equalRight : x xR = x (gapRight word r) := right.trans rightAt.symm
  rw [RayStationStack.coincident_point_parity order injective stations checked equalLeft,
    RayStationStack.coincident_point_parity order injective stations checked equalRight, leftParity,rightParity]
  exact shortParity

/-- Clipping the final ray of a maximal gap preserves the indices and
extreme abscissas of every lower child. The child appears as a maximal
component in the shorter word. -/
theorem spanParity_of_lower_component_of_top_final_ray
    {pre : List Run} {r : Run} {keep : List RayMatching.Mark} {m : RayMatching.Mark}
    {x : WordPoint (RayDiagram.word (pre ++ [r])) → Nat}
    {height : RunIndex (RayDiagram.word (pre ++ [r])) → Nat}
    {order : WordDrawingOrder x height} {injective : Function.Injective height}
    (lower : LowerComponent (gapSegment order injective (Fin.last _)))
    (underRoof : lower.val.ofBelowHeight.Within (gapSegment order injective (Fin.last _)))
    (stations : ∀ {s t}, IsStation (RayDiagram.word (pre ++ [r])) s → x s = x t → s = t)
    (checked : check (drawWord x height) = true)
    (drawn : drawWord x height = pre ++ [r]) (whole : check (pre ++ [r]) = true)
    (marks : r.marks = keep ++ [m])
    (maximal : (Segment.ofColumn whole (Fin.last (RayDiagram.word (pre ++ [r])).length)).IsTop)
    (smaller : ∀ w : List Junction, w.length < (RayDiagram.word (pre ++ [r])).length →
      CheckedSpanSides w) :
    lower.val.ofBelowHeight.SpanSidesOpposite := by
  let long := RayDiagram.word (pre ++ [r])
  let ceiling := Fin.last long.length
  obtain ⟨p, representative⟩ := (gapSegment_bijective order injective).2 lower.val.ofBelowHeight
  obtain ⟨runs,valid,embed,deleted,read,_,_,_,columns,removed,_,_,children,ends⟩ :=
    exists_scaled_top_final_ray_clip_preserving_components_with_endpoints whole marks maximal
  let short := RayDiagram.word runs
  have length : long.length = short.length + 1 := by
    change long = short ++ [_] at read
    rw [read, List.length_append, List.length_singleton]
  obtain ⟨xs,hs,ord,inj,_,drawing⟩ := exists_indexed_drawing_of_check valid
  have shortChecked : check (drawWord xs hs) = true := drawing.symm ▸ valid
  let interval : JunctionInterval long.length short.length := ⟨0, by omega⟩
  let seg := gapSegment order injective
  let segShort := gapSegment ord inj
  have rep : seg p = lower.val.ofBelowHeight := representative
  have castGap (q : Gap long) : cast (congrArg Segment drawn) (seg q) = Segment.ofColumn whole q := by
    rw [CeilingCut.cast_gapSegment_eq_ofColumn order injective whole drawn q]
    congr 1
  have transport {ds es : List Run} (eq : ds = es) (h : Nat) (u v : Segment ds) :
      u.ConnectedBelow h v ↔
        (cast (congrArg Segment eq) u).ConnectedBelow h (cast (congrArg Segment eq) v) := by
    cases eq
    rfl
  have level {ds es : List Run} (eq : ds = es) (s : Segment ds) :
      (cast (congrArg Segment eq) s).height = s.height := by cases eq; rfl
  have heightAt (q : Gap long) : (Segment.ofColumn whole q).height = (seg q).height :=
    (congrArg Segment.height (castGap q)).symm.trans (level drawn (seg q))
  have withinTransport {ds es : List Run} (eq : ds = es) (s t : Segment ds) :
      (cast (congrArg Segment eq) s).Within (cast (congrArg Segment eq) t) ↔ s.Within t := by
    cases eq
    rfl
  have pWithin : (Segment.ofColumn whole p).Within (Segment.ofColumn whole ceiling) := by
    rw [← castGap p, ← castGap ceiling, withinTransport drawn, rep]
    exact underRoof
  have pLow : (Segment.ofColumn whole p).height < (Segment.ofColumn whole ceiling).height := by
    rw [heightAt,heightAt,rep]
    exact (mem_belowHeight.mp lower.val.runMem).2
  have component (q : Gap long) : (seg q).Within lower.val.ofBelowHeight ↔
      ConnectedBelow ((Segment.ofColumn whole ceiling).height - 1)
        (Segment.ofColumn whole p) (Segment.ofColumn whole q) := by
    rw [← castGap p, ← castGap q, ← transport drawn, heightAt ceiling, rep]
    constructor
    · exact fun h => h.symm.mono (Nat.le_pred_of_lt ((mem_belowHeight.mp lower.val.runMem).2))
    · intro path
      have lt : (seg ceiling).height - 1 < (seg ceiling).height := by
        have heightLt : lower.val.run.height < (seg ceiling).height :=
          (mem_belowHeight.mp lower.val.runMem).2
        omega
      have lowered := path.toBelowHeight lt
      simpa only [within_ofBelowHeight_iff, ofBelowHeight_toBelowHeight, toBelowHeight_ofBelowHeight] using
        (within_ofBelowHeight_iff.mpr (lower.property.contains_connected lowered))
  have castShort (q : Gap short) : cast (congrArg Segment drawing) (segShort q) = Segment.ofColumn valid q := by
    rw [CeilingCut.cast_gapSegment_eq_ofColumn ord inj valid drawing q]
    congr 1
  have unchanged {rs ts : List Run} (eq : rs = ts) (s : Segment rs) :
      ((cast (congrArg Segment eq) s).left = s.left) ∧
      ((cast (congrArg Segment eq) s).right = s.right) := by cases eq; exact ⟨rfl,rfl⟩
  have memberBelow (q : Gap long) (qm : (seg q).Within lower.val.ofBelowHeight) :
      (Segment.ofColumn whole q).height < (Segment.ofColumn whole ceiling).height := by
    have lower := ((component q).mp qm).2.1
    change (Segment.ofColumn whole q).height ≤ (Segment.ofColumn whole ceiling).height - 1 at lower
    change (Segment.ofColumn whole p).height < (Segment.ofColumn whole ceiling).height at pLow
    omega
  have lifts (q : Gap long) (qm : (seg q).Within lower.val.ofBelowHeight) :
      ∃ v : Gap short, interval.gap v = q := by
    have ne : q.val ≠ long.length := fun eq => (memberBelow q qm).ne
      (congrArg (fun s => (Segment.ofColumn whole s).height) (Fin.ext eq))
    let v : Gap short := ⟨q.val, by have := q.isLt; omega⟩
    exact ⟨v, Fin.ext (Nat.zero_add _)⟩
  have pMem : (seg p).Within lower.val.ofBelowHeight := representative.symm ▸ Within.refl _
  obtain ⟨start, atStart⟩ := lifts p pMem
  let root := topComponent shortChecked (segShort start)
  have castTop {ds es : List Run} (eq : ds = es) (ok : check es = true) (a b : Segment ds) :
      topComponent (eq.symm ▸ ok) a = topComponent (eq.symm ▸ ok) b ↔ topComponent ok (cast
        (congrArg Segment eq) a) = topComponent ok (cast (congrArg Segment eq) b) := by cases eq; rfl
  have project (q : Gap short) :
      embed (cast (congrArg Segment drawing) (segShort q)) = Segment.ofColumn whole (interval.gap q) := by
    rw [castShort]
    exact columns _ _ (Nat.zero_add _).symm
  have membership (q : Gap short) :
      topComponent shortChecked (segShort q) = root ↔ (seg (interval.gap q)).Within lower.val.ofBelowHeight := by
    have localUnder : (embed (cast (congrArg Segment drawing) (segShort start))).Within deleted := by
      rw [project,atStart,removed]
      exact pWithin
    have eq := children (cast (congrArg Segment drawing) (segShort start))
      (cast (congrArg Segment drawing) (segShort q)) localUnder
    rw [project,project,atStart,removed] at eq
    change topComponent shortChecked (segShort q) = topComponent shortChecked (segShort start) ↔ _
    rw [eq_comm (b := topComponent shortChecked (segShort start)), castTop drawing valid]
    exact eq.trans (component (interval.gap q)).symm
  have coordinates (q : Gap short) (mem : (seg (interval.gap q)).Within lower.val.ofBelowHeight) :
      (segShort q).left = 2 * (seg (interval.gap q)).left + 2 ∧
      (segShort q).right = 2 * (seg (interval.gap q)).right + 2 := by
    have loc := ends (cast (congrArg Segment drawing) (segShort q)) (by
      rw [project,removed]
      exact memberBelow _ mem)
    rw [project, ← castGap] at loc
    exact ⟨((unchanged drawing (segShort q)).1.symm.trans loc.1).trans
      (congrArg (fun t => 2*t+2) (unchanged drawn (seg (interval.gap q))).1),
      ((unchanged drawing (segShort q)).2.symm.trans loc.2).trans
      (congrArg (fun t => 2*t+2) (unchanged drawn (seg (interval.gap q))).2)⟩
  have within (q : Gap short) :
      (segShort q).Within root.val ↔ (seg (interval.gap q)).Within lower.val.ofBelowHeight :=
    (⟨topComponent_eq_of_within shortChecked,fun eq => eq ▸ within_topComponent shortChecked _⟩ : _ ↔ _).trans (membership q)
  have shorter : short.length < long.length := by
    rw [length]
    exact Nat.lt_succ_self _
  exact spanSidesOpposite_of_prefix_projection root stations checked shortChecked
    ⟨_,read.symm⟩ (smaller short shorter) interval.gap (fun _ => Nat.zero_add _) lifts within
    (fun u => 2*u+2) (fun _ _ le => by dsimp; omega) coordinates

/-- Removing an unmarked terminal run keeps the coordinates of every
gap in a lower component and makes that component maximal. -/
theorem spanParity_of_lower_component_of_top_final_turn
    {pre : List Run} {r : Run}
    {x : WordPoint (RayDiagram.word (pre ++ [r])) → Nat}
    {height : RunIndex (RayDiagram.word (pre ++ [r])) → Nat}
    {order : WordDrawingOrder x height} {injective : Function.Injective height}
    (lower : LowerComponent (gapSegment order injective (Fin.last _)))
    (underRoof : lower.val.ofBelowHeight.Within (gapSegment order injective (Fin.last _)))
    (stations : ∀ {s t}, IsStation (RayDiagram.word (pre ++ [r])) s → x s = x t → s = t)
    (checked : check (drawWord x height) = true)
    (drawn : drawWord x height = pre ++ [r]) (whole : check (pre ++ [r]) = true)
    (nonempty : pre ≠ []) (unmarked : r.marks = [])
    (maximal : (Segment.ofColumn whole (Fin.last (RayDiagram.word (pre ++ [r])).length)).IsTop)
    (run : (Segment.ofColumn whole (Fin.last (RayDiagram.word (pre ++ [r])).length)).run = r)
    (span : CheckedSpanSides (RayDiagram.word pre)) :
    lower.val.ofBelowHeight.SpanSidesOpposite := by
  let long := RayDiagram.word (pre ++ [r])
  let short := RayDiagram.word pre
  let ceiling := Fin.last long.length
  let roof := Segment.ofColumn whole ceiling
  let seg := gapSegment order injective
  let old := lower.val.ofBelowHeight
  obtain ⟨p,representative⟩ := (gapSegment_bijective order injective).2 old
  have rep : seg p = old := representative
  obtain ⟨xs,hs,ord,inj,valid,drawing,related,_,children⟩ :=
    CeilingCut.exists_indexed_lower_components_of_terminal_root whole nonempty unmarked roof run maximal
  have wordRead := word_snoc_unmarked pre.dropLast (pre.getLast nonempty) r unmarked
  rw [List.dropLast_append_getLast nonempty] at wordRead
  have len : long.length = short.length + 1 := by
    change (RayDiagram.word (pre ++ [r])).length = (RayDiagram.word pre).length + 1
    rw [wordRead,List.length_append,List.length_singleton]
  let interval : JunctionInterval long.length short.length := ⟨0,by omega⟩
  have index (q : Gap short) : (interval.gap q).val = q.val := Nat.zero_add _
  have castGap (q : Gap long) : cast (congrArg Segment drawn) (seg q) = Segment.ofColumn whole q := by
    rw [CeilingCut.cast_gapSegment_eq_ofColumn order injective whole drawn q]
    congr 1
  have transport {ds es : List Run} (eq : ds = es) (h : Nat) (u v : Segment ds) :
      u.ConnectedBelow h v ↔
        (cast (congrArg Segment eq) u).ConnectedBelow h (cast (congrArg Segment eq) v) := by
    cases eq
    rfl
  have box {ds es : List Run} (eq : ds = es) (s : Segment ds) :
      let t := cast (congrArg Segment eq) s
      t.height = s.height ∧ t.left = s.left ∧ t.right = s.right := by
    cases eq
    exact ⟨rfl,rfl,rfl⟩
  have heightAt (q : Gap long) : (Segment.ofColumn whole q).height = (seg q).height :=
    (congrArg Segment.height (castGap q)).symm.trans (box drawn (seg q)).1
  have withinTransport {ds es : List Run} (eq : ds = es) (s t : Segment ds) :
      (cast (congrArg Segment eq) s).Within (cast (congrArg Segment eq) t) ↔ s.Within t := by
    cases eq
    rfl
  have pWithin : (Segment.ofColumn whole p).Within roof := by
    change (Segment.ofColumn whole p).Within (Segment.ofColumn whole ceiling)
    rw [← castGap p,← castGap ceiling,withinTransport drawn,rep]
    exact underRoof
  have low : old.height < (seg ceiling).height := (mem_belowHeight.mp lower.val.runMem).2
  have component (q : Gap long) :
      (seg q).Within old ↔ ConnectedBelow (roof.height - 1)
        (Segment.ofColumn whole p) (Segment.ofColumn whole q) := by
    change (seg q).Within old ↔ ConnectedBelow ((Segment.ofColumn whole ceiling).height - 1)
      (Segment.ofColumn whole p) (Segment.ofColumn whole q)
    rw [← castGap p,← castGap q,← transport drawn,heightAt ceiling,rep]
    constructor
    · exact fun h => h.symm.mono (Nat.le_pred_of_lt low)
    · intro path
      have lt : (seg ceiling).height - 1 < (seg ceiling).height := by omega
      have lowered := path.toBelowHeight lt
      simpa only [within_ofBelowHeight_iff,ofBelowHeight_toBelowHeight,toBelowHeight_ofBelowHeight] using
        (within_ofBelowHeight_iff.mpr (lower.property.contains_connected lowered))
  have lifts (q : Gap long) (qm : (seg q).Within old) : ∃ v : Gap short, interval.gap v = q := by
    have ne : q.val ≠ long.length := by
      intro atLast
      have same : q = ceiling := Fin.ext atLast
      exact low.not_ge (same ▸ qm.height_le)
    let v : Gap short := ⟨q.val,by have := q.isLt; omega⟩
    exact ⟨v,Fin.ext (index _)⟩
  obtain ⟨start,atStart⟩ := lifts p (rep.symm ▸ Within.refl old)
  let root := topComponent valid (gapSegment ord inj start)
  have membership (q : Gap short) : (gapSegment ord inj q).Within root.val ↔ (seg (interval.gap q)).Within old := by
    have withinIff : (gapSegment ord inj q).Within root.val ↔
        topComponent valid (gapSegment ord inj q) = root :=
      ⟨topComponent_eq_of_within valid,fun eq => eq ▸ within_topComponent valid _⟩
    rw [withinIff,eq_comm]
    exact (children start q p (interval.gap q) ((index start).symm.trans (congrArg Fin.val atStart))
      (index q).symm pWithin).trans (component _).symm
  have coordinates (q : Gap short) :
      (gapSegment ord inj q).left = id (seg (interval.gap q)).left ∧
      (gapSegment ord inj q).right = id (seg (interval.gap q)).right := by
    have eq := (related q (interval.gap q) (index q).symm).trans (castGap (interval.gap q)).symm
    have left := congrArg Segment.left eq
    have right := congrArg Segment.right eq
    exact ⟨(box drawing _).2.1.symm.trans (left.trans (box drawn _).2.1),
      (box drawing _).2.2.symm.trans (right.trans (box drawn _).2.2)⟩
  exact spanSidesOpposite_of_prefix_projection root stations checked valid
    ⟨_,wordRead.symm⟩ span interval.gap index lifts membership id monotone_id (fun q _ => coordinates q)

/-- A covered terminal turn preserves the span parity inherited from
the lower components of the diagram before the turn. -/
theorem spanSidesOpposite_of_covered_unmarked_final
    {pre : List Run} {r : Run}
    {x : WordPoint (RayDiagram.word (pre ++ [r])) → Nat}
    {height : RunIndex (RayDiagram.word (pre ++ [r])) → Nat}
    {order : WordDrawingOrder x height} {injective : Function.Injective height}
    (stations : ∀ {s t}, IsStation (RayDiagram.word (pre ++ [r])) s → x s = x t → s = t)
    (checked : check (drawWord x height) = true)
    (drawn : drawWord x height = pre ++ [r]) (nonempty : pre ≠ []) (unmarked : r.marks = [])
    (maximal : (gapSegment order injective (Fin.last _)).IsTop)
    (covered : GapCovered x height (Fin.last _))
    (smaller : ∀ w : List Junction, w.length < (RayDiagram.word (pre ++ [r])).length → CheckedSpanSides w) :
    (gapSegment order injective (Fin.last _)).SpanSidesOpposite := by
  let ceiling := Fin.last (RayDiagram.word (pre ++ [r])).length
  have whole : check (pre ++ [r]) = true := drawn ▸ checked
  have read := word_snoc_unmarked pre.dropLast (pre.getLast nonempty) r unmarked
  rw [List.dropLast_append_getLast nonempty] at read
  have length : (RayDiagram.word (pre ++ [r])).length = (RayDiagram.word pre).length + 1 := by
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
  obtain ⟨_,⟨chain⟩⟩ := exists_covered_ceiling_chain order injective stations checked covered
  apply chain.spanSidesOpposite_of_children checked covered
  intro k
  let lower := (chain.component k).val
  obtain ⟨p,same⟩ := (gapSegment_bijective order injective).2 lower.val.ofBelowHeight
  have own : chain.Owns k p := by
    change (gapSegment order injective p).Within lower.val.ofBelowHeight
    rw [same]
    exact Within.refl _
  have under := ((chain.mem_lowerColumns_iff_within checked).mp (chain.mem_lowerColumns.mpr ⟨k,own⟩)).2
  exact spanParity_of_lower_component_of_top_final_turn lower (same ▸ under) stations checked drawn whole
    nonempty unmarked isTop run (smaller _ (by omega))

/-- Every lower child of a covered final gap keeps its span parity. -/
theorem _root_.MapFolding.RayFaceAccounting.CoveredCeilingChain.child_span_parity_of_top_final_ray
    {pre : List Run} {r : Run} {keep : List RayMatching.Mark} {m : RayMatching.Mark}
    {x : WordPoint (RayDiagram.word (pre ++ [r])) → Nat}
    {height : RunIndex (RayDiagram.word (pre ++ [r])) → Nat}
    {n : Nat} {order : WordDrawingOrder x height} {injective : Function.Injective height}
    (chain : CoveredCeilingChain order injective (Fin.last _) n)
    (stations : ∀ {s t}, IsStation (RayDiagram.word (pre ++ [r])) s → x s = x t → s = t)
    (checked : check (drawWord x height) = true)
    (drawn : drawWord x height = pre ++ [r]) (whole : check (pre ++ [r]) = true)
    (marks : r.marks = keep ++ [m])
    (maximal : (Segment.ofColumn whole (Fin.last (RayDiagram.word (pre ++ [r])).length)).IsTop)
    (smaller : ∀ w : List Junction, w.length < (RayDiagram.word (pre ++ [r])).length →
      CheckedSpanSides w) (k : Fin (n + 1)) :
    (chain.component k).val.val.ofBelowHeight.SpanSidesOpposite := by
  let lower := (chain.component k).val
  obtain ⟨p, same⟩ := (gapSegment_bijective order injective).2 lower.val.ofBelowHeight
  have own : chain.Owns k p := by
    change (gapSegment order injective p).Within lower.val.ofBelowHeight
    rw [same]
    exact Within.refl _
  have inside := (chain.mem_lowerColumns_iff_within checked).mp (chain.mem_lowerColumns.mpr ⟨k,own⟩)
  exact spanParity_of_lower_component_of_top_final_ray lower (same ▸ inside.2) stations checked
    drawn whole marks maximal smaller

/-- A covered terminal gap with lower component span parities inherits
a complete local order regardless of which ends have exterior ports. -/
theorem Blocks.hasCheckedComponentOrder_of_covered_terminal_ray_with_span_parity
    {pre : List Run} {r : Run} {keep : List RayMatching.Mark} {m : RayMatching.Mark}
    {x : WordPoint (RayDiagram.word (pre ++ [r])) → Nat}
    {height : RunIndex (RayDiagram.word (pre ++ [r])) → Nat} {first : Bool}
    (blocks : Blocks first x) {i : Fin (blocks.boundaries + 1)}
    {order : WordDrawingOrder x height} {injective : Function.Injective height}
    (stations : ∀ {s t}, IsStation (RayDiagram.word (pre ++ [r])) s → x s = x t → s = t)
    (checked : check (drawWord x height) = true)
    (top : ∀ a b : Gap (RayDiagram.word (pre ++ [r])), blocks.index a = blocks.index b ↔
      topComponent checked (gapSegment order injective a) = topComponent checked (gapSegment order injective b))
    (drawn : drawWord x height = pre ++ [r]) (marks : r.marks = keep ++ [m])
    {n : Nat} (chain : CoveredCeilingChain order injective (Fin.last _) n)
    (columns : blocks.columns i = insert (Fin.last _) chain.lowerColumns)
    (covered : GapCovered x height (Fin.last _))
    (parity : ∀ k, (chain.component k).val.val.ofBelowHeight.SpanSidesOpposite)
    (smaller : ∀ short : List Junction, short.length < (RayDiagram.word (pre ++ [r])).length →
      CheckedComponentOrders short) :
    blocks.HasCheckedComponentOrder order injective i := by
  let long := RayDiagram.word (pre ++ [r])
  let ceiling := Fin.last long.length
  have gm : ceiling ∈ blocks.columns i := columns.symm ▸ Finset.mem_insert_self _ _
  have lower (p : Gap long) (pm : p ∈ chain.lowerColumns) :
      height (gapRun long p) < height (gapRun long ceiling) := by
    simpa only [Segment.height, gapSegment_height] using
      ((chain.mem_lowerColumns_iff_within checked).mp pm).1
  have highest {q : Gap long} (qm : q ∈ blocks.columns i) (ne : q ≠ ceiling) :
      height (gapRun long q) < height (gapRun long ceiling) :=
    lower q ((Finset.mem_insert.mp (columns ▸ qm)).resolve_left ne)
  have whole : check (pre ++ [r]) = true := drawn ▸ checked
  have maximal := final_gap_isTop blocks checked top drawn rfl gm (fun _ => highest)
  obtain ⟨children⟩ := chain.exists_child_orders_of_top_final_ray stations checked drawn whole
    marks maximal (chain.opposite_contacts_of_child_span_parity parity) smaller
  have noCut := no_lower_cut_at_final_ray (pre := pre) marks height chain.lowerColumns lower
  obtain ⟨result,enclosed,opposite⟩ := blocks.exists_local_order_of_covered_ceiling_with_span_parity
    chain stations checked covered top columns noCut parity children
  apply blocks.hasCheckedComponentOrder_of_outermost top gm (fun {_} => highest) result ?_ opposite
  intro p pm different
  exact enclosed p ((Finset.mem_insert.mp (columns ▸ pm)).resolve_left different)

/-- The maximal gap after the last ray has opposite span parities.
A covered final gap uses the smaller components of the clipped word;
an uncovered gap has an empty cut on the terminal side. -/
theorem Blocks.spanSidesOpposite_of_marked_final_gap
    {pre : List Run} {r : Run} {keep : List RayMatching.Mark} {m : RayMatching.Mark}
    {x : WordPoint (RayDiagram.word (pre ++ [r])) → Nat}
    {height : RunIndex (RayDiagram.word (pre ++ [r])) → Nat} {first : Bool}
    (blocks : Blocks first x) {i : Fin (blocks.boundaries + 1)}
    {order : WordDrawingOrder x height} {injective : Function.Injective height}
    (stations : ∀ {s t}, IsStation (RayDiagram.word (pre ++ [r])) s → x s = x t → s = t)
    (checked : check (drawWord x height) = true)
    (top : ∀ a b : Gap (RayDiagram.word (pre ++ [r])), blocks.index a = blocks.index b ↔
      topComponent checked (gapSegment order injective a) = topComponent checked (gapSegment order injective b))
    (drawn : drawWord x height = pre ++ [r]) (marks : r.marks = keep ++ [m])
    (gm : Fin.last _ ∈ blocks.columns i)
    (highest : ∀ {p}, p ∈ blocks.columns i → p ≠ Fin.last _ →
      height (gapRun _ p) < height (gapRun _ (Fin.last _)))
    (smaller : ∀ w : List Junction, w.length < (RayDiagram.word (pre ++ [r])).length →
      CheckedSpanSides w) :
    (gapSegment order injective (Fin.last _)).SpanSidesOpposite := by
  let long := RayDiagram.word (pre ++ [r])
  let g := Fin.last long.length
  have whole : check (pre ++ [r]) = true := drawn ▸ checked
  have maximal := final_gap_isTop blocks checked top drawn rfl gm (fun _ => highest)
  by_cases covered : GapCovered x height g
  · obtain ⟨_,⟨chain⟩⟩ := exists_covered_ceiling_chain order injective stations checked covered
    exact chain.spanSidesOpposite_of_children checked covered
      (chain.child_span_parity_of_top_final_ray stations checked drawn whole marks maximal smaller)
  · obtain ⟨cut⟩ := blocks.exists_ceiling_cut_of_uncovered order gm covered (fun _ => highest)
    obtain ⟨runs,valid,embed,deleted,read,_,_,_⟩ :=
      exists_scaled_top_final_ray_clip_preserving_components whole marks maximal
    let short := RayDiagram.word runs
    have len : long.length = short.length + 1 := by
      change long = short ++ [_] at read
      rw [read,List.length_append,List.length_singleton]
    let j : Fin long.length := ⟨short.length, by omega⟩
    have atLast : j.succ = g := Fin.ext (show short.length + 1 = long.length from len.symm)
    exact cut.spanSidesOpposite_of_final_ray order injective stations checked
      (j := j) atLast (last_written_ray read j rfl)

/-- An empty cut through a nonterminal maximal gap has strictly
shorter words on both sides. -/
theorem spanSidesOpposite_of_uncovered_nonterminal
    {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
    (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true)
    {g : Gap word} (maximal : (gapSegment order injective g).IsTop)
    (uncovered : ¬ GapCovered x height g) (head : g ≠ 0) (tail : g ≠ Fin.last word.length)
    (smaller : ∀ short : List Junction, short.length < word.length → CheckedSpanSides short) :
    (gapSegment order injective g).SpanSidesOpposite := by
  obtain ⟨blocks,top⟩ := exists_blocks false order injective stations checked
  let i := blocks.index g
  have gm : g ∈ blocks.columns i := blocks.mem_columns.mpr rfl
  let root := gapSegment order injective g
  have topRoot : (topComponent checked root).val = root := (maximal _ (within_topComponent checked root)).symm
  have highest (p : Gap word) (pm : p ∈ blocks.columns i) (ne : p ≠ g) :
      height (gapRun word p) < height (gapRun word g) := by
    have same := (top p g).mp (blocks.mem_columns.mp pm).symm
    have inside := within_topComponent checked (gapSegment order injective p)
    rw [same,show (topComponent checked (gapSegment order injective g)).val = root from topRoot] at inside
    have low := lt_of_le_of_ne inside.height_le
      (fun eq => ne (gapSegment_injective order injective (inside.eq_of_height_eq checked eq)))
    simpa only [root,Segment.height,gapSegment_height] using low
  obtain ⟨cut⟩ := blocks.exists_ceiling_cut_of_uncovered order gm uncovered highest
  let bound := Finset.univ.sup x
  have within (p : WordPoint word) : x p ≤ bound := Finset.le_sup (Finset.mem_univ p)
  apply cut.spanSidesOpposite_of_shorter_halves order injective stations checked maximal within
  intro b
  apply smaller
  rw [cut.word_normalizedSlice order injective checked within]
  have before : 0 < g.val := Nat.pos_of_ne_zero (fun h => head (Fin.ext h))
  have after : g.val < word.length := lt_of_le_of_ne (Nat.le_of_lt_succ g.isLt) (fun h => tail (Fin.ext h))
  split
  · simp only [List.length_take, Nat.min_eq_left after.le]
    exact after
  · simp only [List.length_drop]
    omega

/-- For an empty cut, the shorter half determines the folded side of
the original span endpoint, even when it extends past the ceiling. -/
theorem CeilingCut.span_half_parity_eq_of_shorter
    {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat} {g : Gap word}
    (cut : CeilingCut x g)
    (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true)
    (maximal : (gapSegment order injective g).IsTop)
    {bound : Nat} (within : ∀ p, x p ≤ bound) (b : Bool)
    (smaller : CheckedSpanSides (RayDiagram.word (cut.normalizedSlice height bound b)))
    (p : WordPoint word)
    (extreme : x p = if b then (gapSegment order injective g).spanLeft
      else (gapSegment order injective g).spanRight) :
    p.val % 2 = (if b then gapLeft word g else gapRight word g).val % 2 := by
  have half := cut.span_half_parity_of_shorter order injective stations checked maximal within b smaller p extreme
  have endpoints : (gapLeft word g).val % 2 ≠ (gapRight word g).val % 2 := by
    cases dir : goingRight word g.val <;> simp [gapLeft,gapRight,dir] <;> omega
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] at half ⊢ <;> omega

set_option maxHeartbeats 1000000 in
/-- The two normalized halves of an uncovered nonterminal ceiling
supply all port comparisons required to reassemble its component. -/
theorem Blocks.hasCheckedComponentOrder_of_uncovered_nonterminal_of_smaller_span_parities
    {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
    {first : Bool} (blocks : Blocks first x) {i : Fin (blocks.boundaries + 1)}
    {order : WordDrawingOrder x height} {injective : Function.Injective height}
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true)
    (top : ∀ a b : Gap word, blocks.index a = blocks.index b ↔
      topComponent checked (gapSegment order injective a) = topComponent checked (gapSegment order injective b))
    {g : Gap word} (gm : g ∈ blocks.columns i)
    (highest : ∀ {p}, p ∈ blocks.columns i → p ≠ g →
      height (gapRun word p) < height (gapRun word g))
    (nonterminal : 0 < g.val ∧ g.val < word.length)
    (uncovered : ¬ GapCovered x height g)
    (smaller : ∀ w : List Junction, w.length < word.length → CheckedComponentOrders w)
    (smallerParity : ∀ w : List Junction, w.length < word.length → CheckedSpanSides w) :
    blocks.HasCheckedComponentOrder order injective i := by
  obtain ⟨cut⟩ := blocks.exists_ceiling_cut_of_uncovered order gm uncovered (fun _ => highest)
  have root := blocks.highest_gap_eq_top_root checked top gm (@highest)
  have maximal := root.symm ▸ (topComponent checked (gapSegment order injective g)).property
  let bound := Finset.univ.sup x
  have within (p : WordPoint word) : x p ≤ bound := Finset.le_sup (Finset.mem_univ p)
  have shorter (b : Bool) : (RayDiagram.word (cut.normalizedSlice height bound b)).length < word.length := by
    rw [cut.word_normalizedSlice order injective checked within b]
    split
    · exact (show (word.take g.val).length ≤ g.val by simp).trans_lt nonterminal.2
    · simp only [List.length_drop]
      omega
  have edge (b : Bool) := cut.span_half_parity_eq_of_shorter order injective stations checked maximal
    within b (smallerParity _ (shorter b))
  have ends {j : Fin word.length} (cross : blocks.index j.castSucc ≠ blocks.index j.succ) :=
    blocks.span_edges_at_interfaces checked top gm (@highest) cross
  have enterSide {j : Fin word.length} (cross : blocks.index j.castSucc ≠ blocks.index j.succ)
      (enter : blocks.index (rightTunnelColumn word j) = i) :
      (markerPoint j).val % 2 = (gapLeft word g).val % 2 :=
    edge true _ ((ends cross).1 enter).symm
  have exitSide {j : Fin word.length} (cross : blocks.index j.castSucc ≠ blocks.index j.succ)
      (exit : blocks.index (leftTunnelColumn word j) = i) :
      (markerPoint j).val % 2 = (gapRight word g).val % 2 :=
    edge false _ ((ends cross).2 exit).symm
  have opposite : (gapLeft word g).val % 2 ≠ (gapRight word g).val % 2 := by
    cases dir : goingRight word g.val <;> simp [gapLeft,gapRight,dir] <;> omega
  apply cut.assemble_of_shorter_component_orders_with_ordered_ports order injective stations checked top
    gm (fun _ => highest) nonterminal ?_ ?_ smaller
  · intro j k p turn cross incident pm ne same
    have attached : GapIncident g j := (turn.imp And.left And.left).imp Eq.symm Eq.symm
    have qAt : GapIncident (portColumn g j) j := by
      unfold portColumn
      split
      · exact Or.inr rfl
      · exact Or.inl rfl
    have qm := port_mem turn
    have jAt := marker_at_end_of_incident_gap (x := x) attached
    have qEnds := marker_at_end_of_incident_gap (x := x) qAt
    have width := order.gaps (portColumn g j)
    have pEq : p = rightTunnelColumn word k ∨ p = leftTunnelColumn word k := by
      cases dir : goingRight word k.val <;>
        simpa [GapIncident,rightTunnelColumn,leftTunnelColumn,dir,or_comm] using incident
    rcases jAt with jLeft | jRight
    · have qLeft : portColumn g j ∈ cut.sideColumns blocks i true := by
        apply (Finset.mem_union.mp qm).resolve_right
        intro onRight
        have bound := (cut.mem_sideColumns.mp onRight).2.2
        change cut.left < x (gapLeft word (portColumn g j)) at bound
        have pos := cut.inside.1
        rcases qEnds with eq | eq <;> omega
      have color := RayStationStack.coincident_point_parity order injective stations checked jLeft
      rcases pEq with enters | exits
      · have pin := cut.entering_port_mem_left gm cross (enters ▸ (blocks.mem_columns.mp pm).symm) (enters ▸ ne)
        exact ⟨true,enters.symm ▸ pin,qLeft⟩
      · have lack := exitSide cross (exits ▸ (blocks.mem_columns.mp pm).symm)
        change (j.val + 1) % 2 = (gapLeft word g).val % 2 at color
        change (k.val + 1) % 2 = (gapRight word g).val % 2 at lack
        exact (opposite (by omega)).elim
    · have qRight : portColumn g j ∈ cut.sideColumns blocks i false := by
        apply (Finset.mem_union.mp qm).resolve_left
        intro onLeft
        have bound := (cut.mem_sideColumns.mp onLeft).2.2
        change x (gapRight word (portColumn g j)) ≤ cut.left at bound
        have pos := cut.inside.2
        rcases qEnds with eq | eq <;> omega
      have color := RayStationStack.coincident_point_parity order injective stations checked jRight
      rcases pEq with enters | exits
      · have lack := enterSide cross (enters ▸ (blocks.mem_columns.mp pm).symm)
        change (j.val + 1) % 2 = (gapRight word g).val % 2 at color
        change (k.val + 1) % 2 = (gapLeft word g).val % 2 at lack
        exact (opposite (by omega)).elim
      · have pin := cut.exiting_port_mem_right gm cross (exits ▸ (blocks.mem_columns.mp pm).symm) (exits ▸ ne)
        exact ⟨false,exits.symm ▸ pin,qRight⟩
  · intro j k jc kc je ke same
    have a := enterSide jc je
    have b := exitSide kc ke
    change (j.val + 1) % 2 = (gapLeft word g).val % 2 at a
    change (k.val + 1) % 2 = (gapRight word g).val % 2 at b
    exact (opposite (by omega)).elim


end MapFolding.ComponentAssembly
