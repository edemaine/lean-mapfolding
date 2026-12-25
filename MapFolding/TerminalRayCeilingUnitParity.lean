import MapFolding.TerminalRayCeilingVisiblePhase

namespace MapFolding.ComponentAssembly

open GluingCandidate RayDiagram RayDiagram.Segment RayFaceAccounting
  StackAssembly TunnelInsertion
open TerminalRayCeilingInternal

/-- Every point strictly between the two outer endpoints of connected
segments is in the interior of a segment in their component. -/
private theorem connected_below_covers_strictly_between
    {runs : List Run} {h : Nat} {a b : Segment runs}
    (connected : ConnectedBelow h a b) {x : Nat} (left : a.left < x) (right : x < b.right) :
    ∃ s, ConnectedBelow h a s ∧ s.left < x ∧ x < s.right := by
  have start := connected.1
  have path := connected.2.2
  clear connected
  induction path with
  | refl => exact ⟨a, ConnectedBelow.refl start, left, right⟩
  | @tail t u pathToT edge ih =>
    by_cases before : x < t.right
    · exact ih before
    · exact ⟨u, ⟨start,edge.2.1,pathToT.tail edge⟩,
        edge.2.2.2.trans_le (Nat.le_of_not_gt before), right⟩

/-- A ray belongs to a sublevel component exactly when its abscissa
is strictly between the component's span endpoints. -/
theorem mem_raysWithin_iff_in_span
    {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
    (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (checked : check (drawWord x height) = true)
    (s : Segment (drawWord x height)) {j : Fin word.length}
    (ray : (word.get j).switchWalls = true) :
    j ∈ raysWithin order injective s ↔ s.spanLeft < x (markerPoint j) ∧ x (markerPoint j) < s.spanRight := by
  let seg := gapSegment order injective
  constructor
  · rintro mem
    obtain ⟨_, before, after⟩ := mem_raysWithin.mp mem
    have left : (seg (leftTunnelColumn word j)).Within s := by
      cases travel : goingRight word j.val
      · simpa [leftTunnelColumn,travel,seg] using after
      · simpa [leftTunnelColumn,travel,seg] using before
    have right : (seg (rightTunnelColumn word j)).Within s := by
      cases travel : goingRight word j.val
      · simpa [rightTunnelColumn,travel,seg] using before
      · simpa [rightTunnelColumn,travel,seg] using after
    obtain ⟨atLeft,atRight⟩ := adjacent_ray_gaps j ray
    exact ⟨(span_bounds left).1.trans_lt ((order.gaps _).trans_eq (congrArg x atLeft)),
      ((congrArg x atRight).symm.trans_lt (order.gaps _)).trans_le (span_bounds right).2⟩
  · rintro ⟨lo,hi⟩
    obtain ⟨a,left,atLeft⟩ := s.spanLeft_attained
    obtain ⟨b,right,atRight⟩ := s.spanRight_attained
    have path : ConnectedBelow s.height a b := ConnectedBelow.trans left (ConnectedBelow.symm right)
    obtain ⟨v,within,fromLeft,fromRight⟩ := connected_below_covers_strictly_between
      path (atLeft.trans_lt lo) (hi.trans_eq atRight.symm)
    obtain ⟨p,rfl⟩ := (gapSegment_bijective order injective).2 v
    have pass : InGap x (markerPoint j) p := ⟨fromLeft,fromRight⟩
    have low := RayStationStack.through_higher order injective (geometryValid_of_check checked).2 ray pass
    have lowA : (seg j.castSucc).height < (seg p).height := by
      simpa only [seg, Segment.height, gapSegment_height] using low
    have lowB : (seg j.succ).height < (seg p).height := by
      simpa only [seg, Segment.height, gapSegment_height, ← ray_same_run j ray] using low
    have under : (seg p).Within s := ConnectedBelow.trans within.symm left
    exact mem_raysWithin.mpr ⟨ray,
      (Within.of_overlap lowA.le (gap_overlap_at_end pass (order.gaps _) (Or.inr rfl)).symm).trans under,
      (Within.of_overlap lowB.le (gap_overlap_at_end pass (order.gaps _) (Or.inl rfl)).symm).trans under⟩

set_option maxHeartbeats 350000 in
private theorem rightEndParity_eq_of_aligned_insertion
    {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
    (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (old : check (drawWord x height) = true) (s : AlignedRayPair (drawWord x height))
    (valid : check s.diagram = true)
    (beforeBound : ∀ r, r ∈ drawWord x height → s.selected r = true →
      ∀ p ∈ r.start :: (s.prefixMarks r).map Prod.fst, if r.forward then p < s.left else s.right < p)
    (afterBound : ∀ r, r ∈ drawWord x height → s.selected r = true →
      ∀ p ∈ (s.suffixMarks r).map Prod.fst ++ [r.finish], if r.forward then s.right < p else p < s.left)
    {p q : Gap word} (hp : height (gapRun word p) ≤ s.ceiling)
    (hq : height (gapRun word q) ≤ s.ceiling)
    (pLeft : x (gapLeft word p) < s.left) (pRight : s.left < x (gapRight word p))
    (qLeft : x (gapLeft word q) < s.left) (qRight : s.left < x (gapRight word q)) :
    rightEndParity word p = rightEndParity word q := by
  obtain ⟨coords, levels, newOrder, newRead⟩ := exists_drawWord_of_check valid
  have newCheck : check (drawWord coords levels) = true := by rw [newRead]; exact valid
  have newInjective := drawWord_height_injective_of_check newCheck
  have aligned {j k : Fin (RayDiagram.word s.diagram).length}
      (rj : (RayDiagram.word s.diagram).get j = .north)
      (rk : (RayDiagram.word s.diagram).get k = .north)
      (cj : (junctionAbscissas s.diagram)[j.val]? = some s.left)
      (ck : (junctionAbscissas s.diagram)[k.val]? = some s.left) : j.val % 2 = k.val % 2 := by
    have position (i : Fin (RayDiagram.word s.diagram).length)
        (p : (junctionAbscissas s.diagram)[i.val]? = some s.left) : coords (markerPoint i) = s.left := by
      rw [← congrArg junctionAbscissas newRead, junctionAbscissas_drawWord, List.getElem?_map] at p
      have lim : i.val < (List.finRange (RayDiagram.word s.diagram).length).length := by simp
      rw [List.getElem?_eq_getElem lim] at p
      have letter : (List.finRange (RayDiagram.word s.diagram).length)[i.val] = i := by apply Fin.ext; simp
      rw [letter] at p
      exact Option.some.inj p
    exact (RayStationStack.aligned_agree newOrder newInjective
      (drawWord_stations_separate_of_check newOrder newCheck) newCheck
      (rj ▸ rfl) (rk ▸ rfl) ((position j cj).trans (position k ck).symm)).2
  have index (g : Gap word) (heightBound : height (gapRun word g) ≤ s.ceiling)
      (lo : x (gapLeft word g) < s.left) (hi : s.left < x (gapRight word g)) :
      ∃ j : Fin (RayDiagram.word s.diagram).length,
        (RayDiagram.word s.diagram).get j = .north ∧
        (junctionAbscissas s.diagram)[j.val]? = some s.left ∧
        j.val % 2 = rightEndParity word g := by
    let seg := gapSegment order injective g
    let r := seg.run
    obtain ⟨before,after,read⟩ := List.append_of_mem seg.runMem
    have rLeft : r.left ≤ s.left := by
      have span := seg.run.point_between_edges (List.all_eq_true.mp (ordered_of_check old) r seg.runMem)
        (Run.segment_endpoints_mem seg.segmentMem).1
      exact span.1.trans lo.le
    have rRight : s.left ≤ r.right := by
      have span := seg.run.point_between_edges (List.all_eq_true.mp (ordered_of_check old) r seg.runMem)
        (Run.segment_endpoints_mem seg.segmentMem).2
      exact hi.le.trans span.2
    have rHeight : r.height = height (gapRun word g) := gapSegment_height order injective g
    have hit : s.selected r = true := by
      change (decide (r.height ≤ s.ceiling) && r.covers s.left) = true
      simp [rHeight,heightBound,Run.covers,rLeft,rRight]
    have initial := beforeBound r seg.runMem hit
    have final := afterBound r seg.runMem hit
    obtain ⟨u,v,sides,data⟩ := s.old_gap_index read initial final
    let k := (before.flatMap (fun q => (q.points.zip q.points.tail).map (q.height, ·))).length +
      (s.prefixMarks r).length
    change _[k]? = _ at data
    rw [drawWord_traversalData order, List.getElem?_map] at data
    have within : k < word.length + 1 := by
      by_contra! not
      rw [List.getElem?_eq_none (by simpa using not)] at data
      cases data
    let i : Gap word := ⟨k,within⟩
    rw [List.getElem?_eq_getElem (by simpa using within)] at data
    have atK : k < (List.finRange (word.length + 1)).length := by simpa using within
    have entry : (List.finRange (word.length + 1))[k]'atK = i := by apply Fin.ext; simp [i]
    rw [entry] at data
    have facts := Option.some.inj data
    change (if r.forward then u < s.left ∧ s.right < v else v < s.left ∧ s.right < u) at sides
    have ⟨atU,atV⟩ := Prod.mk.inj (congrArg Prod.snd facts)
    change x i.castSucc = u at atU
    change x i.succ = v at atV
    have sameRun : (gapSegment order injective i).run = r :=
      drawWord_run_eq_of_height injective (gapSegment order injective i).runMem seg.runMem
        ((gapSegment_height order injective i).trans (congrArg Prod.fst facts))
    have endPoints := gapSegment_traversalEndpoints order injective old i
    have dir : goingRight word i.val = r.forward := by
      have width := order.gaps i
      have span := (gapSegment order injective i).nonempty old
      rw [Segment.traversalEndpoints,sameRun] at endPoints
      cases k₁ : goingRight word i.val <;> cases k₂ : r.forward <;>
        simp only [gapLeft,gapRight,k₁,k₂,Bool.false_eq_true,↓reduceIte,Prod.mk.injEq] at width endPoints ⊢ <;> omega
    have ⟨leftI,rightI⟩ : (gapSegment order injective i).left < s.left ∧
        s.left < (gapSegment order injective i).right := by
      rw [Segment.traversalEndpoints,sameRun] at endPoints
      have apart := s.apart
      cases k₂ : r.forward <;>
        simp only [k₂,Bool.false_eq_true,↓reduceIte,Prod.mk.injEq] at endPoints sides <;> omega
    have throughG : seg.left < s.left ∧ s.left < seg.right := ⟨lo,hi⟩
    have sameGap : i = g := by
      by_contra diff
      have sep := r.segments_separated (List.all_eq_true.mp (ordered_of_check old) r seg.runMem)
        (sameRun ▸ (gapSegment order injective i).segmentMem) seg.segmentMem
      have distinct : ((gapSegment order injective i).left,(gapSegment order injective i).right) ≠
          (seg.left,seg.right) := by
        intro pair
        apply diff (gapSegment_injective order injective ?_)
        have eqOfBounds {u v : Segment (drawWord x height)}
            (run : u.run = v.run) (ends : (u.left,u.right) = (v.left,v.right)) : u = v := by
          cases u
          cases v
          cases run
          obtain ⟨l,r⟩ := Prod.mk.inj ends
          cases l
          cases r
          rfl
        exact eqOfBounds sameRun pair
      rcases sep distinct with left | right
      · exact rightI.not_ge (left.trans throughG.1.le)
      · exact throughG.2.not_ge (right.trans leftI.le)
    let jVal := ((before.map s.update).flatMap (fun q => (q.points.zip q.points.tail).map (q.height, ·))).length +
      (s.prefixMarks r).length + if r.forward then 0 else 1
    have mark := s.word_at_left_marker read hit
    have jIn : jVal < (RayDiagram.word s.diagram).length := (List.getElem?_eq_some_iff.mp mark.1).choose
    let j : Fin (RayDiagram.word s.diagram).length := ⟨jVal,jIn⟩
    refine ⟨j,Option.some.inj ((List.getElem?_eq_getElem jIn).symm.trans mark.1),mark.2,?_⟩
    rw [← sameGap, rightEndParity,dir]
    have parity := s.preceding_gaps_parity before
    change jVal % 2 = _
    dsimp [jVal,i,k]
    cases r.forward <;> simp only [Bool.false_eq_true,↓reduceIte] <;> omega
  obtain ⟨j,jRay,jx,jParity⟩ := index p hp pLeft pRight
  obtain ⟨k,kRay,kx,kParity⟩ := index q hq qLeft qRight
  exact jParity.symm.trans ((aligned jRay kRay jx kx).trans kParity)


set_option maxHeartbeats 1000000 in
private theorem rightEndParity_eq_of_clean_unit
    {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
    (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (checked : check (drawWord x height) = true) (unit ceiling : Nat)
    (empty : ∀ g : Gap word, height (gapRun word g) ≤ ceiling →
      x (gapLeft word g) ≤ unit → unit < x (gapRight word g) →
      ∀ j : Fin word.length, (word.get j).switchWalls = true →
        ¬ InGap x (markerPoint j) g)
    {p q : Gap word} (hp : height (gapRun word p) ≤ ceiling)
    (hq : height (gapRun word q) ≤ ceiling)
    (pLeft : x (gapLeft word p) ≤ unit) (pRight : unit < x (gapRight word p))
    (qLeft : x (gapLeft word q) ≤ unit) (qRight : unit < x (gapRight word q)) :
    rightEndParity word p = rightEndParity word q := by
  let z (p : WordPoint word) := 3 * x p
  let runs := drawWord z height
  have ord : WordDrawingOrder z height := ⟨fun g => by dsimp [z]; have := order.gaps g; omega,
    order.east,order.west⟩
  have old : check runs = true := by
    change check (drawWord ((3 * ·) ∘ x) (id ∘ height)) = true
    rw [drawWord_reindex]
    exact (show CoordinateOrder (drawWord x height) (3 * ·) id from
      ⟨fun {_ _} _ _ => by omega,fun {_ _} _ _ => Iff.rfl⟩).check_reindex.trans checked
  let a := 3 * unit + 1
  let b := 3 * unit + 2
  have clear (r : Run) (hr : r ∈ runs) (c : Nat) (hc : c ∈ r.points) : c < a ∨ b < c := by
    change r ∈ drawWord ((3 * ·) ∘ x) (id ∘ height) at hr
    rw [drawWord_reindex] at hr
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp hr
    have points : (u.reindex (3 * ·) id).points = u.points.map (3 * ·) := by
      simp [Run.points,Run.reindex,List.map_append,List.map_map,Function.comp_def]
      intros
      rfl
    rw [points] at hc
    obtain ⟨d,_,rfl⟩ := List.mem_map.mp hc
    dsimp [a,b]
    omega
  let s := AlignedRayPair.atWindow a b (by dsimp [a,b]; omega) ceiling clear
  have bounds (r : Run) (hr : r ∈ runs) (hit : s.selected r = true) :=
    AlignedRayPair.window_bounds old a b s.apart ceiling clear hr hit
  have safe (r : Run) (hr : r ∈ runs) (hit : s.selected r = true) (l u : Nat)
      (gap : (l,u) ∈ r.segments) (lo : l < a) (hi : b < u)
      (t : Run) (ht : t ∈ runs) (m : RayMatching.Mark) (hm : m ∈ t.marks) :
      ¬ (l < m.1 ∧ m.1 < u) := by
    let seg : Segment runs := ⟨r,l,u,hr,gap⟩
    obtain ⟨g,read⟩ := (gapSegment_bijective ord injective).2 seg
    have level : height (gapRun word g) = r.height := by
      rw [← gapSegment_height ord injective,read]
    have left : z (gapLeft word g) = l := congrArg Segment.left read
    have right : z (gapRight word g) = u := congrArg Segment.right read
    have low : height (gapRun word g) ≤ ceiling := by
      rw [level]
      exact of_decide_eq_true (Bool.and_eq_true_iff.mp hit).1
    obtain ⟨j,c,tag,_,pos⟩ := drawWord_mark_origin_of_order ord ht hm
    have ray : (word.get j).switchWalls = true := by
      rw [switchWalls_eq_isRay]
      simp [tag]
    have atMark : m.1 = z (markerPoint j) := congrArg Prod.fst pos
    intro here
    apply empty g low (by dsimp [z,a] at left lo; omega) (by dsimp [z,b] at right hi; omega) j ray
    unfold InGap
    dsimp [z] at left right atMark
    omega
  have valid := s.check_diagram old (fun r hr hit => (bounds r hr hit).1)
    (fun r hr hit => (bounds r hr hit).2) safe
  apply rightEndParity_eq_of_aligned_insertion ord injective old s valid
    (fun r hr hit => (bounds r hr hit).1) (fun r hr hit => (bounds r hr hit).2) hp hq
  all_goals dsimp [z,a,s,AlignedRayPair.atWindow]; omega

/-- The folded right side is constant in a sublevel component that
retains no rays. -/
theorem exists_rightEndParity_of_no_internal_rays
    {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
    (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (checked : check (drawWord x height) = true)
    (root : Segment (drawWord x height))
    (none : raysWithin order injective root = ∅) :
    ∃ v, ∀ p : Gap word, (gapSegment order injective p).Within root → rightEndParity word p = v := by
  let seg := gapSegment order injective
  have clear {j : Fin word.length} (ray : (word.get j).switchWalls = true)
      {q : Gap word} (own : (seg q).Within root) : ¬ InGap x (markerPoint j) q := by
    intro passes
    have limit := span_bounds own
    have left : root.spanLeft < x (markerPoint j) := limit.1.trans_lt passes.1
    have right : x (markerPoint j) < root.spanRight := passes.2.trans_le limit.2
    have mem := (mem_raysWithin_iff_in_span order injective checked root ray).mpr ⟨left,right⟩
    rw [none] at mem
    exact Finset.notMem_empty _ mem
  let phase (g : Segment (drawWord x height)) :=
    rightEndParity word ((gapSegment_bijective order injective).surjective.hasRightInverse.choose g)
  have phase_gap (p : Gap word) : phase (seg p) = rightEndParity word p := by
    exact congrArg (rightEndParity word) (gapSegment_injective order injective
      ((gapSegment_bijective order injective).surjective.hasRightInverse.choose_spec (seg p)))
  have step {u v : Segment (drawWord x height)} (owned : u.Within root)
      (edge : OverlapsBelow root.height u v) : phase u = phase v := by
    obtain ⟨p,rfl⟩ := (gapSegment_bijective order injective).2 u
    obtain ⟨q,rfl⟩ := (gapSegment_bijective order injective).2 v
    rw [phase_gap,phase_gap]
    let atX := max (x (gapLeft word p)) (x (gapLeft word q))
    have pLo : x (gapLeft word p) ≤ atX := le_max_left _ _
    have qLo : x (gapLeft word q) ≤ atX := le_max_right _ _
    have pHi : atX < x (gapRight word p) := max_lt (order.gaps p) edge.2.2.2
    have qHi : atX < x (gapRight word q) := max_lt edge.2.2.1 (order.gaps q)
    have level (p : Gap word) : (seg p).height = height (gapRun word p) :=
      gapSegment_height order injective p
    apply rightEndParity_eq_of_clean_unit order injective checked atX root.height _ _ _
      pLo pHi qLo qHi
    · intro g low fromG untilG j ray
      apply clear ray
      have overlaps : (seg g).Overlaps (seg p) := ⟨fromG.trans_lt pHi,pLo.trans_lt untilG⟩
      have path := ConnectedBelow.of_overlap (show (seg g).height ≤ root.height from (level g).trans_le low)
        owned.height_le overlaps
      exact path.trans owned
    · exact (level p).symm.trans_le edge.1
    · exact (level q).symm.trans_le edge.2.1
  have pathPhase {p : Segment (drawWord x height)}
      (path : Relation.ReflTransGen (OverlapsBelow root.height) root p) : phase root = phase p := by
    induction path with
    | refl => rfl
    | @tail a b reach edge ih =>
      exact ih.trans (step (ConnectedBelow.symm ⟨le_rfl,edge.1,reach⟩) edge)
  have all (p : Segment (drawWord x height)) (own : p.Within root) : phase root = phase p :=
    pathPhase own.symm.2.2
  exact ⟨phase root, fun p own => (phase_gap p).symm.trans (all _ own).symm⟩

/-- All gaps of a sublevel component with no internal rays have the same
folded right side. This also fixes the phase along the upper boundary. -/
theorem visibleGapsHaveSpanPhase_of_no_internal_rays
    {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
    (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (checked : check (drawWord x height) = true)
    (root : Segment (drawWord x height))
    (none : raysWithin order injective root = ∅) :
    root.VisibleGapsHaveSpanPhase order injective := by
  obtain ⟨v, uniform⟩ := exists_rightEndParity_of_no_internal_rays order injective checked root none
  obtain ⟨right,owned,endpt⟩ := root.spanRight_attained
  obtain ⟨q,rfl⟩ := (gapSegment_bijective order injective).2 right
  intro p pm _ _ _ _ t edge
  have atRight : x t = x (gapRight word q) := edge.trans endpt.symm
  have same := RayStationStack.coincident_point_parity order injective
    (drawWord_stations_separate_of_check order checked) checked atRight
  have cut : (t.val + 1) % 2 = rightEndParity word q := by
    cases dir : goingRight word q.val <;> simp [gapRight,rightEndParity,dir] at same ⊢ <;> omega
  rw [cut, uniform q owned, uniform p pm]

private def LowerUnitCovered {word : List Junction} (x : WordPoint word → Nat)
    (height : RunIndex word → Nat) (g : Gap word) (t : Nat) : Prop :=
  ∃ q : Gap word, height (gapRun word q) < height (gapRun word g) ∧
    x (gapLeft word q) ≤ t ∧ t < x (gapRight word q)

private theorem visible_not_inside_lower_span
    {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
    (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (checked : check (drawWord x height) = true) {g : Gap word}
    (child : LowerComponent (gapSegment order injective g)) {j : Fin word.length}
    (visible : VisibleToGap x height j g) :
    ¬ (child.val.spanLeft < x (markerPoint j) ∧ x (markerPoint j) < child.val.spanRight) := by
  rintro ⟨lo,hi⟩
  have lo' := (spans_ofBelowHeight child.val).1.trans_lt lo
  have hi' := hi.trans_eq (spans_ofBelowHeight child.val).2.symm
  let c := child.val.ofBelowHeight
  obtain ⟨l,lc,atLeft⟩ := c.spanLeft_attained
  obtain ⟨r,rc,atRight⟩ := c.spanRight_attained
  obtain ⟨p,pm,passL,passR⟩ := connected_below_covers_strictly_between (ConnectedBelow.trans lc rc.symm)
    (atLeft.trans_lt lo') (hi'.trans_eq atRight.symm)
  obtain ⟨q,rfl⟩ := (gapSegment_bijective order injective).2 p
  have pass : InGap x (markerPoint j) q := ⟨passL,passR⟩
  have above := RayStationStack.through_higher order injective (geometryValid_of_check checked).2 visible.1 pass
  have lowChild : c.height < (gapSegment order injective g).height := (mem_belowHeight.mp child.val.runMem).2
  have low : (gapSegment order injective q).height < (gapSegment order injective g).height :=
    (pm.2.1.trans_lt lowChild)
  have span := Horizontal.gap_in_run_span_of_gaps order.gaps q
  apply visible.2.2.2
  exact ⟨q,above,by simpa only [Segment.height,gapSegment_height] using low,
    span.1.trans pass.1.le,pass.2.le.trans span.2⟩

set_option maxHeartbeats 800000 in
private theorem rightEndParity_eq_of_one_sided_unit
    {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
    (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (checked : check (drawWord x height) = true) (unit ceiling : Nat)
    (safe : ∀ g : Gap word, height (gapRun word g) ≤ ceiling →
      x (gapLeft word g) ≤ unit → unit < x (gapRight word g) →
      ((∀ j, VisibleToGap x height j g → unit < x (markerPoint j)) ∧
        ∀ t, x (gapLeft word g) ≤ t → t < unit → LowerUnitCovered x height g t) ∨
      ((∀ j, VisibleToGap x height j g → x (markerPoint j) ≤ unit) ∧
        ∀ t, unit < t → t < x (gapRight word g) → LowerUnitCovered x height g t))
    {p q : Gap word} (hp : height (gapRun word p) ≤ ceiling)
    (hq : height (gapRun word q) ≤ ceiling)
    (pLeft : x (gapLeft word p) ≤ unit) (pRight : unit < x (gapRight word p))
    (qLeft : x (gapLeft word q) ≤ unit) (qRight : unit < x (gapRight word q)) :
    rightEndParity word p = rightEndParity word q := by
  let z (p : WordPoint word) := 3 * x p
  let runs := drawWord z height
  have ord : WordDrawingOrder z height := ⟨fun g => by dsimp [z]; have := order.gaps g; omega,
    order.east,order.west⟩
  have scaled : runs = (drawWord x height).map (Run.reindex (3 * ·) id) :=
    drawWord_reindex x height (3 * ·) id
  have old : check runs = true := by
    rw [scaled]
    exact (show CoordinateOrder (drawWord x height) (3 * ·) id from
      ⟨fun {_ _} _ _ => by omega,fun {_ _} _ _ => Iff.rfl⟩).check_reindex.trans checked
  let a := 3 * unit + 1
  let b := 3 * unit + 2
  have sep (r : Run) (hr : r ∈ runs) : ∃ L R, r.left = 3 * L ∧ r.right = 3 * R := by
    rw [scaled] at hr
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp hr
    refine ⟨v.left,v.right,?_,?_⟩
    · change min (3 * v.start) (3 * v.finish) = 3 * min v.start v.finish
      omega
    · change max (3 * v.start) (3 * v.finish) = 3 * max v.start v.finish
      omega
  have clear (r : Run) (hr : r ∈ runs) (c : Nat) (hc : c ∈ r.points) : c < a ∨ b < c := by
    rw [scaled] at hr
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp hr
    have points : (u.reindex (3 * ·) id).points = u.points.map (3 * ·) := by
      simp [Run.points,Run.reindex,List.map_append,List.map_map,Function.comp_def]
      intros
      rfl
    rw [points] at hc
    obtain ⟨d,_,rfl⟩ := List.mem_map.mp hc
    dsimp [a,b]
    omega
  let s := AlignedRayPair.atWindow a b (by dsimp [a,b]; omega) ceiling clear
  have bounds (r : Run) (hr : r ∈ runs) (hit : s.selected r = true) :=
    AlignedRayPair.window_bounds old a b s.apart ceiling clear hr hit
  have noBlock {g : Gap word} {t : Run} (ht : t ∈ runs) (m : RayMatching.Mark)
      (hm : m ∈ t.marks) (seen : visible runs t (gapSegment ord injective g).run m.1 = true)
      (lo : z (gapLeft word g) < m.1) (hi : m.1 < z (gapRight word g)) :
      ∃ j : Fin word.length, m.1 = z (markerPoint j) ∧ VisibleToGap x height j g := by
    obtain ⟨j,c,tag,level,pos⟩ := drawWord_mark_origin_of_order ord ht hm
    have ray : (word.get j).switchWalls = true := by rw [switchWalls_eq_isRay]; simp [tag]
    have atX := congrArg Prod.fst pos
    have seen' := Bool.and_eq_true_iff.mp seen
    have below : height (gapRun word j.castSucc) < height (gapRun word g) := by
      rw [← level,← gapSegment_height ord injective]
      exact of_decide_eq_true (Bool.and_eq_true_iff.mp seen'.1).1
    refine ⟨j,atX,ray,⟨?_,?_⟩,below,?_⟩
    · dsimp [z] at lo atX
      omega
    · dsimp [z] at hi atX
      omega
    · rintro ⟨k,above,below,withinL,withinR⟩
      obtain ⟨mid,member,mh,ml,mr⟩ := drawWord_run_of_gap_of_order ord.gaps injective k
      have hL : mid.left ≤ m.1 := by rw [ml,atX]; dsimp [z]; omega
      have hR : m.1 ≤ mid.right := by rw [mr,atX]; dsimp [z]; omega
      have lowMid : t.height < mid.height := by rwa [level,mh]
      have upperMid : mid.height < (gapSegment ord injective g).run.height := by
        rwa [mh,gapSegment_height ord injective]
      have blocker : (runs.any fun r =>
          t.height < r.height && r.height < (gapSegment ord injective g).run.height && r.covers m.1) = true :=
        List.any_eq_true.mpr ⟨mid,member,by simp [lowMid,upperMid,Run.covers,hL,hR]⟩
      simp [visible,blocker] at seen
  have fromOriginal {g : Gap word} {t : Nat}
      (covers : LowerUnitCovered x height g (t/3)) :
      ∃ low ∈ runs, low.height < (gapSegment ord injective g).run.height ∧ low.left ≤ t ∧ t < low.right := by
    obtain ⟨k,below,lo,hi⟩ := covers
    let seg := gapSegment ord injective k
    refine ⟨seg.run,seg.runMem,?_,?_,?_⟩
    · simpa only [seg,gapSegment_height] using below
    · have bound : z (gapLeft word k) ≤ t := by dsimp [z]; omega
      exact (seg.run.point_between_edges (List.all_eq_true.mp (ordered_of_check old) seg.run seg.runMem)
        (Run.segment_endpoints_mem seg.segmentMem).1).1.trans bound
    · have bound : t < z (gapRight word k) := by dsimp [z]; omega
      exact bound.trans_le (seg.run.point_between_edges
        (List.all_eq_true.mp (ordered_of_check old) seg.run seg.runMem)
        (Run.segment_endpoints_mem seg.segmentMem).2).2
  have safePair (r : Run) (hr : r ∈ runs) (hit : s.selected r = true) (l u : Nat)
      (gap : (l,u) ∈ r.segments) (lo : l < a) (hi : b < u) :
      ((∀ q ∈ runs, ∀ m ∈ q.marks, l < m.1 → m.1 < a → visible runs q r m.1 = false) ∧
        (constrained runs r b u = true → constrained runs r l u = true)) ∨
      ((∀ q ∈ runs, ∀ m ∈ q.marks, b < m.1 → m.1 < u → visible runs q r m.1 = false) ∧
        (constrained runs r l a = true → constrained runs r l u = true)) := by
    let seg : Segment runs := ⟨r,l,u,hr,gap⟩
    obtain ⟨g,read⟩ := (gapSegment_bijective ord injective).2 seg
    have level : height (gapRun word g) = r.height := by rw [← gapSegment_height ord injective,read]
    have left : z (gapLeft word g) = l := congrArg Segment.left read
    have right : z (gapRight word g) = u := congrArg Segment.right read
    have low : height (gapRun word g) ≤ ceiling := by
      rw [level]
      exact of_decide_eq_true (Bool.and_eq_true_iff.mp hit).1
    have underlying : (gapSegment ord injective g).run = r := congrArg Segment.run read
    rcases safe g low (by dsimp [z,a] at left lo; omega) (by dsimp [z,b] at right hi; omega) with
      ⟨onlyRight,before⟩ | ⟨onlyLeft,after⟩
    · apply Or.inl
      constructor
      · intro t ht m hm lowMark highMark
        apply Bool.eq_false_iff.mpr
        intro visible
        obtain ⟨j,pos,seen⟩ := noBlock ht m hm (underlying.symm ▸ visible)
          (left.trans_lt lowMark) (by dsimp [a,b,z] at *; omega)
        have side := onlyRight j seen
        dsimp [a,z] at highMark pos
        omega
      · intro fragment
        apply (constrained_iff _ _ _ _).mpr
        intro k lk ku
        by_cases earlier : k < 3 * unit
        · rw [← underlying]
          exact fromOriginal (before (k/3) (by dsimp [z] at left; omega) (by omega))
        · by_cases later : b ≤ k
          · exact (constrained_iff _ _ _ _).mp fragment k later ku
          · obtain ⟨v,hv,level,vl,vr⟩ := (constrained_iff _ _ _ _).mp fragment b le_rfl hi
            obtain ⟨L,R,vl',vr'⟩ := sep v hv
            refine ⟨v,hv,level,?_,?_⟩ <;> dsimp [b] at * <;> omega
    · apply Or.inr
      constructor
      · intro t ht m hm lowMark highMark
        apply Bool.eq_false_iff.mpr
        intro visible
        obtain ⟨j,pos,seen⟩ := noBlock ht m hm (underlying.symm ▸ visible)
          (by dsimp [a,b,z] at *; omega) (highMark.trans_eq right.symm)
        have side := onlyLeft j seen
        dsimp [b,z] at lowMark pos
        omega
      · intro fragment
        apply (constrained_iff _ _ _ _).mpr
        intro k lk ku
        by_cases later : 3 * (unit+1) ≤ k
        · rw [← underlying]
          exact fromOriginal (after (k/3) (by omega) (by dsimp [z] at right; omega))
        · by_cases earlier : k < a
          · exact (constrained_iff _ _ _ _).mp fragment k lk earlier
          · obtain ⟨v,hv,level,vl,vr⟩ := (constrained_iff _ _ _ _).mp fragment (3*unit)
              (by dsimp [z,a] at left lo; omega) (by dsimp [a]; omega)
            obtain ⟨L,R,vl',vr'⟩ := sep v hv
            exact ⟨v,hv,level,by dsimp [a] at *; omega,by omega⟩
  have valid := s.check_diagram_of_one_sided_visible_marks old (fun r hr hit => (bounds r hr hit).1)
    (fun r hr hit => (bounds r hr hit).2) safePair
  apply rightEndParity_eq_of_aligned_insertion ord injective old s valid
    (fun r hr hit => (bounds r hr hit).1) (fun r hr hit => (bounds r hr hit).2) hp hq
  all_goals dsimp [z,a,s,AlignedRayPair.atWindow]; omega

set_option maxHeartbeats 450000 in
theorem TerminalRayCeilingInternal.child_side_phase_at_boundary
    {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
    {order : WordDrawingOrder x height} {injective : Function.Injective height}
    (checked : check (drawWord x height) = true) {g : Gap word}
    (child : LowerComponent (gapSegment order injective g)) (b : Bool)
    (edge : if b then
      x (gapLeft word g) ≤ child.val.spanLeft ∧ child.val.spanLeft < x (gapRight word g) ∧
        x (gapRight word g) ≤ child.val.spanRight
      else child.val.spanLeft ≤ x (gapLeft word g) ∧ x (gapLeft word g) < child.val.spanRight ∧
        child.val.spanRight ≤ x (gapRight word g))
    (phase : child.val.ofBelowHeight.SpanSidesOpposite) :
    ∀ t : WordPoint word, x t = child.val.spanRight → (t.val + 1) % 2 = rightEndParity word g := by
  let s := child.val.ofBelowHeight
  let seg := gapSegment order injective
  have spanL : s.spanLeft = child.val.spanLeft := (spans_ofBelowHeight child.val).1
  have spanR : s.spanRight = child.val.spanRight := (spans_ofBelowHeight child.val).2
  let unit := if b then child.val.spanLeft else child.val.spanRight - 1
  have nonzero : 0 < child.val.spanRight := by
    have width := s.span_nonempty checked
    rw [spanL,spanR] at width
    omega
  have roofLo : x (gapLeft word g) ≤ unit := by
    cases b <;> simp only [unit, Bool.false_eq_true, ↓reduceIte] at edge ⊢ <;> omega
  have roofHi : unit < x (gapRight word g) := by
    cases b <;> simp only [unit, Bool.false_eq_true, ↓reduceIte] at edge ⊢ <;> omega
  have lowRoot : s.height < (seg g).height := (mem_belowHeight.mp child.val.runMem).2
  obtain ⟨p,owned,atEdge⟩ :
      ∃ p : Gap word, (seg p).Within s ∧
        (if b then x (gapLeft word p) = s.spanLeft else x (gapRight word p) = s.spanRight) := by
    cases b
    · obtain ⟨u,own,eq⟩ := s.spanRight_attained
      obtain ⟨p,rfl⟩ := (gapSegment_bijective order injective).2 u
      exact ⟨p,own,eq⟩
    · obtain ⟨u,own,eq⟩ := s.spanLeft_attained
      obtain ⟨p,rfl⟩ := (gapSegment_bijective order injective).2 u
      exact ⟨p,own,eq⟩
  have pLo : x (gapLeft word p) ≤ unit := by
    cases b
    · change x (gapRight word p) = s.spanRight at atEdge
      rw [spanR] at atEdge
      have width := order.gaps p
      dsimp [unit]
      omega
    · change x (gapLeft word p) = s.spanLeft at atEdge
      simpa only [unit, ↓reduceIte, spanL] using atEdge.le
  have pHi : unit < x (gapRight word p) := by
    cases b
    · change x (gapRight word p) = s.spanRight at atEdge
      rw [spanR] at atEdge
      dsimp [unit]
      omega
    · change x (gapLeft word p) = s.spanLeft at atEdge
      rw [spanL] at atEdge
      change child.val.spanLeft < x (gapRight word p)
      rw [← atEdge]
      exact order.gaps p
  have pLow : height (gapRun word p) ≤ height (gapRun word g) := by
    have le := owned.height_le.trans lowRoot.le
    simpa only [seg,Segment.height,gapSegment_height] using le
  have childUnit (t : Nat) (left : child.val.spanLeft ≤ t) (right : t < child.val.spanRight) :
      LowerUnitCovered x height g t := by
    obtain ⟨w,inside,a,c⟩ := child.val.spans_are_covered left right
    let z := w.ofBelowHeight
    obtain ⟨j,read⟩ := (gapSegment_bijective order injective).2 z
    have low : z.height < (seg g).height := (mem_belowHeight.mp w.runMem).2
    refine ⟨j,?_,?_,?_⟩
    · have below : (seg j).height < (seg g).height := by rwa [show seg j = z from read]
      simpa only [seg,Segment.height,gapSegment_height] using below
    · change (seg j).left ≤ t
      rwa [show seg j = z from read]
    · change t < (seg j).right
      rwa [show seg j = z from read]
  have unitIn : child.val.spanLeft ≤ unit ∧ unit < child.val.spanRight := by
    have width := s.span_nonempty checked
    rw [spanL,spanR] at width
    cases b <;> simp only [unit,Bool.false_eq_true,↓reduceIte] <;> omega
  have phaseEq : rightEndParity word g = rightEndParity word p := by
    apply rightEndParity_eq_of_one_sided_unit order injective checked unit (height (gapRun word g)) _
      le_rfl pLow roofLo roofHi pLo pHi
    intro q low lo hi
    rcases lt_or_eq_of_le low with lower | equal
    · have low' : (seg q).height < (seg g).height := by
        simpa only [seg,Segment.height,gapSegment_height] using lower
      have own := (child.contains_iff_span checked low').mp
        ((child.contains_iff_span_overlap checked low').mpr ⟨unitIn.1.trans_lt hi,lo.trans_lt unitIn.2⟩)
      cases b
      · apply Or.inr
        refine ⟨?_,fun t later inside => ?_⟩
        · intro j seen
          have right := seen.2.1.2
          dsimp [unit] at *
          have rightSide : x (gapRight word q) ≤ child.val.spanRight := own.2
          omega
        · dsimp [unit] at later
          have rightSide : x (gapRight word q) ≤ child.val.spanRight := own.2
          exact (by omega : False).elim
      · apply Or.inl
        refine ⟨?_,fun t start earlier => ?_⟩
        · intro j seen
          have left := seen.2.1.1
          dsimp [unit] at *
          have leftSide : child.val.spanLeft ≤ x (gapLeft word q) := own.1
          omega
        · dsimp [unit] at earlier
          have leftSide : child.val.spanLeft ≤ x (gapLeft word q) := own.1
          exact (by omega : False).elim
    · have overlap : (seg q).Overlaps (seg g) := ⟨lo.trans_lt roofHi,roofLo.trans_lt hi⟩
      have sameHeight : (seg q).height = (seg g).height := by
        simpa only [seg,Segment.height,gapSegment_height] using equal
      have same := (Within.of_overlap sameHeight.le overlap).eq_of_height_eq checked sameHeight
      have eq : q = g := gapSegment_injective order injective same
      subst q
      cases b
      · apply Or.inl
        have sides : child.val.spanLeft ≤ x (gapLeft word g) ∧
            x (gapLeft word g) < child.val.spanRight ∧ child.val.spanRight ≤ x (gapRight word g) := edge
        refine ⟨?_,fun t l r => childUnit t (sides.1.trans l) (r.trans_le unitIn.2.le)⟩
        intro j seen
        by_contra! before
        exact visible_not_inside_lower_span order injective checked child seen
          ⟨sides.1.trans_lt seen.2.1.1,before.trans_lt unitIn.2⟩
      · apply Or.inr
        have sides : x (gapLeft word g) ≤ child.val.spanLeft ∧
            child.val.spanLeft < x (gapRight word g) ∧ x (gapRight word g) ≤ child.val.spanRight := edge
        refine ⟨?_,fun t l r => childUnit t (unitIn.1.trans l.le) (r.trans_le sides.2.2)⟩
        intro j seen
        by_contra! after
        exact visible_not_inside_lower_span order injective checked child seen
          ⟨unitIn.1.trans_lt after,seen.2.1.2.trans_le sides.2.2⟩
  intro t atRight
  have stations : ∀ {a b}, IsStation word a → x a = x b → a = b :=
    drawWord_stations_separate_of_check order checked
  have eq : (t.val + 1) % 2 = rightEndParity word p := by
    cases b
    · have same := RayStationStack.coincident_point_parity order injective stations checked
        (atRight.trans ((show x (gapRight word p) = s.spanRight from atEdge).trans spanR).symm)
      cases travel : goingRight word p.val <;>
        simp only [gapRight,rightEndParity,travel,Bool.false_eq_true,↓reduceIte,Fin.val_succ,Fin.val_castSucc] at same ⊢ <;> omega
    · have opposite := phase (gapLeft word p) t atEdge (atRight.trans spanR.symm)
      cases travel : goingRight word p.val <;>
        simp only [gapLeft,rightEndParity,travel,Bool.false_eq_true,↓reduceIte,Fin.val_succ,Fin.val_castSucc] at opposite ⊢ <;> omega
  exact eq.trans phaseEq.symm

theorem TerminalRayCeilingInternal.uncovered_span_edge
    {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
    {order : WordDrawingOrder x height} {injective : Function.Injective height}
    (checked : check (drawWord x height) = true) {g : Gap word}
    (uncovered : ¬ GapCovered x height g)
    (phase : ∀ child : LowerComponent (gapSegment order injective g),
      child.val.ofBelowHeight.Within (gapSegment order injective g) →
        child.val.ofBelowHeight.SpanSidesOpposite) (b : Bool) :
    let roof := gapSegment order injective g
    (if b then roof.spanLeft = roof.left else roof.spanRight = roof.right) ∨
    ∃ child : LowerComponent roof, child.val.ofBelowHeight.Within roof ∧
      (if b then child.val.spanLeft = roof.spanLeft ∧
        child.val.spanLeft ≤ roof.left ∧ roof.left < child.val.spanRight
       else child.val.spanRight = roof.spanRight ∧
        child.val.spanLeft < roof.right ∧ roof.right ≤ child.val.spanRight) ∧
      ∀ t : WordPoint word, x t = child.val.spanRight → (t.val + 1) % 2 = rightEndParity word g := by
  let roof := gapSegment order injective g
  have cannot_span (child : LowerComponent roof) :
      ¬ (child.val.spanLeft ≤ roof.left ∧ roof.right ≤ child.val.spanRight) := by
    rintro ⟨left,right⟩
    apply uncovered
    intro p lo hi
    obtain ⟨s,_,a,b⟩ := child.val.spans_are_covered (left.trans lo) (hi.trans_le right)
    obtain ⟨q,read⟩ := (gapSegment_bijective order injective).2 s.ofBelowHeight
    have heightBound : s.ofBelowHeight.height < roof.height := (mem_belowHeight.mp s.runMem).2
    have low : height (gapRun word q) < height (gapRun word g) := by
      have below : (gapSegment order injective q).height < roof.height := by rwa [read]
      simpa only [roof,Segment.height,gapSegment_height] using below
    have span := Horizontal.gap_in_run_span_of_gaps order.gaps q
    have atLeft : x (gapLeft word q) ≤ x p := (congrArg Segment.left read).trans_le a
    have atRight : x p < x (gapRight word q) := b.trans_eq (congrArg Segment.right read).symm
    exact ⟨q,low,span.1.trans atLeft,atRight.trans_le span.2⟩
  have lowerChild (p : Segment (drawWord x height)) (under : p.Within roof) (diff : p ≠ roof) :
      ∃ child : LowerComponent roof, p.Within child.val.ofBelowHeight ∧
        child.val.ofBelowHeight.Within roof ∧
        child.val.spanLeft < roof.right ∧ roof.left < child.val.spanRight := by
    obtain ⟨child,own,near⟩ := Segment.exists_lower_component_of_within checked under diff
    have below : child.val.ofBelowHeight.height < roof.height :=
      (mem_belowHeight.mp child.val.runMem).2
    have inside : child.val.ofBelowHeight.Within roof := by
      rcases own.containers_chain under with within | higher
      · exact within
      · exact (below.not_ge higher.height_le).elim
    exact ⟨child,own,inside,near⟩
  cases b
  · by_cases aligned : roof.spanRight = roof.right
    · exact Or.inl aligned
    obtain ⟨edge,atRoof,atRight⟩ := roof.spanRight_attained
    have diff : edge ≠ roof := fun eq => aligned (atRight.symm.trans (congrArg Segment.right eq))
    obtain ⟨child,owned,inside,near,_⟩ := lowerChild edge atRoof diff
    have hi := (span_bounds owned).2
    rw [(spans_ofBelowHeight child.val).2] at hi
    have outer : child.val.spanRight = roof.spanRight :=
      le_antisymm ((spans_ofBelowHeight child.val).2.symm.trans_le (inside.span_nested).2) (atRight.symm.trans_le hi)
    have right : roof.right ≤ child.val.spanRight :=
      (span_bounds (Within.refl roof)).2.trans_eq outer.symm
    have left : roof.left ≤ child.val.spanLeft := by
      exact le_of_lt (lt_of_not_ge fun bound => cannot_span child ⟨bound,right⟩)
    exact Or.inr ⟨child,inside,⟨outer,near,right⟩,
      child_side_phase_at_boundary checked child true ⟨left,near,right⟩ (phase child inside)⟩
  · by_cases aligned : roof.spanLeft = roof.left
    · exact Or.inl aligned
    obtain ⟨edge,atRoof,atLeft⟩ := roof.spanLeft_attained
    have diff : edge ≠ roof := fun eq => aligned (atLeft.symm.trans (congrArg Segment.left eq))
    obtain ⟨child,owned,inside,_,near⟩ := lowerChild edge atRoof diff
    have lo := (span_bounds owned).1
    rw [(spans_ofBelowHeight child.val).1] at lo
    have outer : child.val.spanLeft = roof.spanLeft :=
      le_antisymm (lo.trans_eq atLeft) ((inside.span_nested).1.trans_eq (spans_ofBelowHeight child.val).1)
    have left : child.val.spanLeft ≤ roof.left :=
      outer.trans_le (span_bounds (Within.refl roof)).1
    have right : child.val.spanRight ≤ roof.right := by
      exact le_of_lt (lt_of_not_ge fun bound => cannot_span child ⟨left,bound⟩)
    exact Or.inr ⟨child,inside,⟨outer,left,near⟩,
      child_side_phase_at_boundary checked child false ⟨left,near,right⟩ (phase child inside)⟩

theorem TerminalRayCeilingInternal.span_end_phase_of_uncovered_and_children
    {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
    {order : WordDrawingOrder x height} {injective : Function.Injective height}
    (checked : check (drawWord x height) = true) {g : Gap word}
    (uncovered : ¬ GapCovered x height g)
    (parity : ∀ child : LowerComponent (gapSegment order injective g),
      child.val.ofBelowHeight.Within (gapSegment order injective g) →
        child.val.ofBelowHeight.SpanSidesOpposite) :
    (∀ l : WordPoint word, x l = (gapSegment order injective g).spanLeft → l.val % 2 = rightEndParity word g) ∧
    (∀ r : WordPoint word, x r = (gapSegment order injective g).spanRight → (r.val + 1) % 2 = rightEndParity word g) := by
  have stations : ∀ {s t}, IsStation word s → x s = x t → s = t :=
    drawWord_stations_separate_of_check order checked
  constructor
  · intro l atL
    rcases uncovered_span_edge checked uncovered parity true with aligned | ⟨child,inside,⟨outer,_,_⟩,phase⟩
    · have agree := RayStationStack.coincident_point_parity order injective stations checked
        (atL.trans (show _ = x (gapLeft word g) from aligned))
      cases travel : goingRight word g.val <;>
        simp only [gapLeft,rightEndParity,travel,Bool.false_eq_true,↓reduceIte,Fin.val_succ,Fin.val_castSucc] at agree ⊢ <;>
        omega
    · obtain ⟨p,pos⟩ := span_right_word_point order injective child.val.ofBelowHeight
      have right := pos.trans (spans_ofBelowHeight child.val).2
      have left := atL.trans (outer.symm.trans (spans_ofBelowHeight child.val).1.symm)
      have opposite := parity child inside l p left pos
      have same := phase p right
      omega
  · intro r atR
    rcases uncovered_span_edge checked uncovered parity false with aligned | ⟨child,_,⟨outer,_,_⟩,phase⟩
    · have agree := RayStationStack.coincident_point_parity order injective stations checked
        (atR.trans (show _ = x (gapRight word g) from aligned))
      cases travel : goingRight word g.val <;>
        simp only [gapRight,rightEndParity,travel,Bool.false_eq_true,↓reduceIte,Fin.val_succ,Fin.val_castSucc] at agree ⊢ <;>
        omega
    · exact phase r (atR.trans outer.symm)

/-- Opposite span sides of lower components propagate across an
uncovered gap, even when the gap is strictly below another component. -/
theorem spanSidesOpposite_of_uncovered_and_children
    {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
    {order : WordDrawingOrder x height} {injective : Function.Injective height}
    (checked : check (drawWord x height) = true) {g : Gap word}
    (uncovered : ¬ GapCovered x height g)
    (parity : ∀ child : LowerComponent (gapSegment order injective g),
      child.val.ofBelowHeight.Within (gapSegment order injective g) →
        child.val.ofBelowHeight.SpanSidesOpposite) :
    (gapSegment order injective g).SpanSidesOpposite := by
  obtain ⟨left, right⟩ := span_end_phase_of_uncovered_and_children checked uncovered parity
  intro l r atL atR
  have h1 := left l atL
  have h2 := right r atR
  omega

/-- Every sublevel overlap component in a checked drawing has opposite
folded sides at its two span endpoints. -/
theorem spanSidesOpposite_of_check
    {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
    (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (checked : check (drawWord x height) = true) (g : Gap word) :
    (gapSegment order injective g).SpanSidesOpposite := by
  let seg := gapSegment order injective
  induction g using (measure (fun p : Gap word => (seg p).height)).wf.induction with
  | h g ih =>
    have childParity (child : LowerComponent (seg g)) :
        child.val.ofBelowHeight.SpanSidesOpposite := by
      obtain ⟨p, read⟩ := (gapSegment_bijective order injective).2 child.val.ofBelowHeight
      have low : (seg p).height < (seg g).height := by
        rw [show seg p = _ from read]
        exact (mem_belowHeight.mp child.val.runMem).2
      exact read ▸ ih p low
    by_cases covered : GapCovered x height g
    · have stations : ∀ {s t}, IsStation word s → x s = x t → s = t :=
        drawWord_stations_separate_of_check order checked
      obtain ⟨m, ⟨chain⟩⟩ := exists_covered_ceiling_chain order injective stations checked covered
      exact chain.spanSidesOpposite_of_children checked covered (fun t => childParity (chain.component t).val)
    · exact spanSidesOpposite_of_uncovered_and_children checked covered (fun child _ => childParity child)

theorem checkedSpanSides (word : List Junction) : CheckedSpanSides word := by
  intro x height order injective checked g _
  exact spanSidesOpposite_of_check order injective checked g


end MapFolding.ComponentAssembly
