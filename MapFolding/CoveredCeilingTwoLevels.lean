import MapFolding.CoveredCeilingAssembly
import MapFolding.CoveredRunCeiling
import MapFolding.CoveredCeilingBlock

/-! A covered ceiling two levels above a floor run has children
consisting of single floor gaps or a balanced floor interval under an
intermediate gap. Order the children independently before joining them. -/

namespace MapFolding.ComponentAssembly

open GluingCandidate RayDiagram RayDiagram.Segment RayFaceAccounting RayMatching
  StackAssembly TunnelInsertion TunnelWallOrder

variable {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
variable {order : WordDrawingOrder x height} {injective : Function.Injective height}
variable {g : Gap word} {m start n : Nat}

private theorem ordered_gaps_of_same_run {a b : Gap word}
    (ordered : ∀ g, x (gapLeft word g) < x (gapRight word g))
    (before : a < b) (same : gapRun word a = gapRun word b) :
    if goingRight word a.val then x (gapRight word a) ≤ x (gapLeft word b)
    else x (gapRight word b) ≤ x (gapLeft word a) := by
  have coord := Horizontal.weak_order_on_run_of_gaps ordered (congrArg Fin.val same)
    (s := a.succ) (u := b.castSucc) (Nat.le_succ _) (Nat.le_succ _) before
  have dir : goingRight word a.val = goingRight word b.val :=
    congrArg (fun r : RunIndex word => r.val % 2 == 0) same
  cases heading : goingRight word a.val <;>
    simpa [gapLeft,gapRight,heading,← dir] using coord

/-- The portion of a ray run belonging to one child is a consecutive interval. -/
theorem _root_.MapFolding.RayFaceAccounting.CoveredCeilingChain.owns_subrun
    (chain : CoveredCeilingChain order injective g m)
    (checked : check (drawWord x height) = true) (floor : RayRun word start n)
    (i : Fin (m+1))
    (inhabited : ∃ p ∈ rayRunColumns word start n, chain.Owns i p) :
    ∃ l k, l+k ≤ start+n ∧ start ≤ l ∧
      ∀ p, p ∈ rayRunColumns word l k ↔ p ∈ rayRunColumns word start n ∧ chain.Owns i p := by
  classical
  let cols := (rayRunColumns word start n).filter (chain.Owns i)
  have nonempty : cols.Nonempty := by
    obtain ⟨p,pm,own⟩ := inhabited
    exact ⟨p,Finset.mem_filter.mpr ⟨pm,own⟩⟩
  let a := cols.min' nonempty
  let b := cols.max' nonempty
  have am := Finset.mem_filter.mp (cols.min'_mem nonempty)
  have bm := Finset.mem_filter.mp (cols.max'_mem nonempty)
  have bounds (p : Gap word) (pm : p ∈ cols) : a ≤ p ∧ p ≤ b :=
    ⟨cols.min'_le p pm,cols.le_max' p pm⟩
  have a_le_b : a.val ≤ b.val := (bounds a (cols.min'_mem nonempty)).2
  have cutoff := Nat.add_sub_of_le a_le_b
  obtain ⟨lo,_⟩ := mem_rayRunColumns.mp am.1
  obtain ⟨_,hi⟩ := mem_rayRunColumns.mp bm.1
  refine ⟨a.val,b.val-a.val,cutoff.symm ▸ hi,lo,fun p => ?_⟩
  rw [mem_rayRunColumns,cutoff]
  constructor
  · rintro ⟨ap,pb⟩
    have insideB := pb
    have pm := mem_rayRunColumns.mpr ⟨lo.trans ap,insideB.trans hi⟩
    refine ⟨pm,?_⟩
    by_cases atA : p = a
    · exact atA.symm ▸ am.2
    by_cases atB : p = b
    · exact atB.symm ▸ bm.2
    have beforeP : a < p := lt_of_le_of_ne ap (Ne.symm atA)
    have afterP : p < b := lt_of_le_of_ne insideB atB
    have orderA := ordered_gaps_of_same_run order.gaps beforeP (floor.sameRun am.1 pm)
    have orderB := ordered_gaps_of_same_run order.gaps afterP (floor.sameRun pm bm.1)
    have direction : goingRight word a.val = goingRight word p.val :=
      congrArg (fun r : RunIndex word => r.val % 2 == 0) (floor.sameRun am.1 pm)
    obtain ⟨lowA,leftA,rightA⟩ := (chain.owns_iff_span_overlap checked).mp am.2
    obtain ⟨_,leftB,rightB⟩ := (chain.owns_iff_span_overlap checked).mp bm.2
    apply (chain.owns_iff_span_overlap checked).mpr
    refine ⟨(congrArg height (floor.sameRun pm am.1)).trans_lt lowA,?_⟩
    rw [← direction] at orderB
    have width := order.gaps p
    cases dir : goingRight word a.val <;> simp only [dir, Bool.false_eq_true, ite_false, ite_true] at orderA orderB
    · exact ⟨leftB.trans_le (orderB.trans_lt width).le,(width.trans_le orderA).trans rightA⟩
    · exact ⟨leftA.trans_le (orderA.trans_lt width).le,(width.trans_le orderB).trans rightB⟩
  · rintro ⟨pm,own⟩
    have ⟨ap,pb⟩ := bounds p (Finset.mem_filter.mpr ⟨pm,own⟩)
    exact ⟨ap, pb⟩

private theorem walk_without_self_edges {α : Type*} {r : α → α → Prop} {a b : α}
    (path : Relation.ReflTransGen r a b) :
    Relation.ReflTransGen (fun p q => p ≠ q ∧ r p q) a b := by
  induction path with
  | refl => exact .refl
  | @tail p q _ step ih =>
    by_cases same : p = q
    · exact same ▸ ih
    · exact ih.tail ⟨same,step⟩

/-- If only two run heights lie below a covered ceiling, each child is
either a single lower gap or an upper gap with its overlapping lower gaps. -/
theorem _root_.MapFolding.RayFaceAccounting.CoveredCeilingChain.two_level_child
    (chain : CoveredCeilingChain order injective g m)
    (checked : check (drawWord x height) = true)
    {lo hi : Nat} (levels : ∀ p : Gap word, height (gapRun word p) < height (gapRun word g) →
      height (gapRun word p) = lo ∨ height (gapRun word p) = hi)
    (different : lo < hi) (i : Fin (m+1)) :
    ∃ crown : Gap word, chain.Owns i crown ∧
      ((height (gapRun word crown) = lo ∧ ∀ p, chain.Owns i p ↔ p = crown) ∨
       (height (gapRun word crown) = hi ∧ ∀ p, chain.Owns i p ↔
         p = crown ∨ height (gapRun word p) = lo ∧ GapOverlap x p crown)) := by
  let seg := gapSegment order injective
  let root := (chain.component i).val.val.ofBelowHeight
  obtain ⟨crown, atCrown⟩ := (gapSegment_bijective order injective).surjective root
  change seg crown = root at atCrown
  have ownsCrown : chain.Owns i crown := by
    change (seg crown).Within root
    rw [atCrown]
    exact Within.refl root
  have heightRoot : root.height = height (gapRun word crown) :=
    atCrown ▸ gapSegment_height order injective crown
  have rootLow : root.height < height (gapRun word g) := by
    have below := (mem_belowHeight.mp (chain.component i).val.val.runMem).2
    change root.height < (seg g).height at below
    exact below.trans_eq (gapSegment_height order injective g)
  have low (p : Gap word) (belongs : chain.Owns i p) : height (gapRun word p) < height (gapRun word g) :=
    (chain.owns_iff_span_overlap checked |>.mp belongs).1
  have topUnique {p : Gap word} (own : chain.Owns i p) (level : height (gapRun word p) = root.height) :
      p = crown := by
    have own' : ConnectedBelow root.height (seg p) root := own
    have same := own'.top_unique checked ((gapSegment_height order injective p).trans level) rfl
    exact (gapSegment_bijective order injective).injective (same.trans atCrown.symm)
  refine ⟨crown,ownsCrown,?_⟩
  rcases levels crown (low crown ownsCrown) with atLo | atHi
  · refine Or.inl ⟨atLo,fun p => ⟨fun owner => ?_,fun eq => eq.symm ▸ ownsCrown⟩⟩
    have hd : height (gapRun word p) ≤ root.height :=
      (gapSegment_height order injective p).symm ▸ owner.height_le
    exact topUnique owner ((levels p (low p owner)).elim
      (fun atP => atP.trans (heightRoot.trans atLo).symm)
      (fun atP => (different.not_ge (by rwa [atP,heightRoot,atLo] at hd)).elim))
  · refine Or.inr ⟨atHi,fun p => ⟨fun owner => ?_,?_⟩⟩
    by_cases eq : p = crown
    · exact Or.inl eq
    · have atLo : height (gapRun word p) = lo := (levels p (low p owner)).resolve_right
        (fun atP => eq (topUnique owner (atP.trans (heightRoot.trans atHi).symm)))
      have connected : ConnectedBelow root.height (seg p) root := owner
      let edge (a b : Segment (drawWord x height)) :=
        a ≠ b ∧ OverlapsBelow root.height a b
      have path : Relation.ReflTransGen edge (seg p) root :=
        walk_without_self_edges connected.2.2
      have differentSeg : seg p ≠ root := fun same => eq
        ((gapSegment_bijective order injective).injective (same.trans atCrown.symm))
      obtain ⟨next,step,rest⟩ := path.cases_head.resolve_left differentSeg
      obtain ⟨q,atQ⟩ := (gapSegment_bijective order injective).surjective next
      have qb : height (gapRun word q) < height (gapRun word g) :=
        (gapSegment_height order injective q).symm ▸ ((show next.height ≤ root.height from step.2.2.1).trans_lt rootLow |>
          fun proof => (congrArg Segment.height atQ).trans_lt proof)
      have pqOverlap : GapOverlap x p q := by
        have overlap := step.2.2.2
        rw [← atQ] at overlap
        exact overlap
      have qHi : height (gapRun word q) = hi :=
        (levels q qb).resolve_left (fun qLo => by
          have ne : p ≠ q := fun same => step.1 ((congrArg seg same).trans atQ)
          have same := injective (atLo.trans qLo.symm)
          exact DiagramCut.gap_run_ne_of_overlap order.gaps ne pqOverlap same)
      have ownQ : chain.Owns i q := by
        change (gapSegment order injective q).Within root
        rw [atQ]
        exact ⟨step.2.2.1,le_rfl,
          Relation.ReflTransGen.mono (fun _ _ edge => edge.2) _ _ rest⟩
      exact Or.inr ⟨atLo,topUnique ownQ (qHi.trans (heightRoot.trans atHi).symm) ▸ pqOverlap⟩
    · rintro (rfl | ⟨atLo,overlap⟩)
      · exact ownsCrown
      · change (seg p).Within root
        rw [← atCrown]
        have heights := (gapSegment_height order injective p).trans atLo
        have heightCrown := (gapSegment_height order injective crown).trans atHi
        exact Within.of_overlap (heights.trans_le (different.le.trans_eq heightCrown.symm)) overlap


/-- A covered ceiling with a single floor run and a single intervening
height has child orders whenever the intervening gaps are covered. -/
theorem _root_.MapFolding.RayFaceAccounting.CoveredCeilingChain.child_orders_of_two_levels
    (chain : CoveredCeilingChain order injective g m) (first : Bool)
    (stations : ∀ {p q}, IsStation word p → x p = x q → p = q)
    (checked : check (drawWord x height) = true)
    {lo hi : Nat} (levels : ∀ p : Gap word, height (gapRun word p) < height (gapRun word g) →
      height (gapRun word p) = lo ∨ height (gapRun word p) = hi)
    (different : lo < hi)
    (floor : RayRun word start n)
    (floorGaps : ∀ p : Gap word, height (gapRun word p) = lo ↔ p ∈ rayRunColumns word start n)
    (upperCovered : ∀ p : Gap word, height (gapRun word p) = hi → GapCovered x height p)
    (touches : ∀ q : Gap word, height (gapRun word q) = hi →
      ∃ p ∈ rayRunColumns word start n, GapOverlap x p q)
    (opposite : ∀ j k : Fin m, j.val + 1 = k.val → (chain.ray j).val.val % 2 ≠ (chain.ray k).val.val % 2) :
    Nonempty (∀ i, (chain.partition first stations checked opposite).ChildOrder height i) := by
  classical
  let partition := chain.partition first stations checked opposite
  suffices localOrders : ∀ i, Nonempty (partition.ChildOrder height i) from
    ⟨fun i => Classical.choice (localOrders i)⟩
  intro i
  obtain ⟨crown,ownCrown,cases⟩ := chain.two_level_child checked levels different i
  have inPart {p : Gap word} : p ∈ partition.part i ↔ chain.Owns i p :=
    chain.mem_partition_part stations checked opposite
  rcases cases with ⟨_,singleton⟩ | ⟨high,owns⟩
  · apply chain.child_order_of_no_retained_cuts first stations checked opposite i
    intro j both
    exact j.castSucc_lt_succ.ne (((singleton _).mp both.1).trans ((singleton _).mp both.2).symm)
  obtain ⟨lower,lowerFloor,overlap⟩ := touches crown high
  have lowerInside : chain.Owns i lower := (owns _).mpr (Or.inr ⟨(floorGaps _).mpr lowerFloor,overlap⟩)
  obtain ⟨s,k,endRun,startRun,subrun⟩ := chain.owns_subrun checked floor i ⟨lower,lowerFloor,lowerInside⟩
  let strip : RayRun word s k := ⟨endRun.trans floor.bound,fun j lj rj =>
    floor.rays j (startRun.trans lj) (rj.trans_le endRun)⟩
  have absent : crown ∉ rayRunColumns word s k := fun mem =>
    different.ne (((floorGaps _).mpr ((subrun _).mp mem).1).symm.trans high)
  have lowCrown : height (gapRun word crown) < height (gapRun word g) :=
    ((chain.owns_iff_span_overlap checked).mp ownCrown).1
  have low (p : Gap word) (pm : p ∈ rayRunColumns word s k) :
      height (gapRun word p) = lo := (floorGaps _).mpr ((subrun _).mp pm).1
  have visible (j : Fin word.length) : VisibleToGap x height j crown ↔ ∃ a : Fin k, strip.cut a = j := by
    constructor
    · intro seen
      have floorL := (levels j.castSucc (seen.2.2.1.trans lowCrown)).resolve_right (fun atHi =>
        seen.2.2.1.ne (atHi.trans high.symm))
      have floorR := (congrArg height (ray_same_run j seen.1)).symm.trans floorL
      have member {p : Gap word} (hp : height (gapRun word p) = lo) (endAt : GapIncident p j) :
          p ∈ rayRunColumns word s k := (subrun _).mpr
        ⟨(floorGaps _).mp hp,(owns _).mpr (Or.inr ⟨hp,(gap_overlap_at_end seen.2.1 (order.gaps p) (endAt.elim (fun eq => Or.inr (eq.symm ▸ rfl)) (fun eq => Or.inl (eq.symm ▸ rfl)))).symm⟩)⟩
      obtain ⟨l,_⟩ := mem_rayRunColumns.mp (member floorL (Or.inl rfl))
      obtain ⟨_,r⟩ := mem_rayRunColumns.mp (member floorR (Or.inr rfl))
      change s ≤ j.val at l
      change j.val+1 ≤ s+k at r
      exact ⟨⟨j.val-s,by omega⟩,Fin.ext (Nat.add_sub_of_le l)⟩
    · rintro ⟨a,rfl⟩
      let j := strip.cut a
      have jl : j.castSucc ∈ rayRunColumns word s k := strip.gap_mem a.castSucc
      have jr : j.succ ∈ rayRunColumns word s k := by
        have eq : strip.gap a.succ = j.succ := Fin.ext (Nat.add_assoc s a.val 1).symm
        exact eq ▸ strip.gap_mem a.succ
      have ray := strip.rays j (Nat.le_add_right _ _) (Nat.add_lt_add_left a.isLt _)
      have ports := adjacent_ray_gaps j ray
      have inGap : InGap x (markerPoint j) crown := by
        have region {p : Gap word} (pm : p ∈ rayRunColumns word s k) : GapOverlap x p crown :=
          ((owns _).mp ((subrun _).mp pm).2).resolve_left (fun eq => absent (eq ▸ pm)) |>.2
        have left : GapOverlap x (leftTunnelColumn word j) crown := region (by
          cases dir : goingRight word j.val <;> simp [leftTunnelColumn,dir,jl,jr])
        have right : GapOverlap x (rightTunnelColumn word j) crown := region (by
          cases dir : goingRight word j.val <;> simp [rightTunnelColumn,dir,jl,jr])
        exact ⟨congrArg x ports.1 ▸ left.2,congrArg x ports.2 ▸ right.1⟩
      refine ⟨ray,inGap,(low _ jl).trans_lt (different.trans_eq high.symm),?_⟩
      rintro ⟨p,bottom,top,_,_⟩
      rw [low _ jl] at bottom
      rw [high] at top
      exact (levels p (top.trans (high.symm.trans_lt lowCrown))).elim
        (fun eq => bottom.ne eq.symm) (fun eq => top.ne eq)
  have balance := strip.balance_of_visible_cuts order injective checked (upperCovered _ high) visible
  have columns : partition.part i = insert crown (rayRunColumns word s k) := by
    ext p
    rw [inPart,Finset.mem_insert,subrun,← floorGaps p,owns]
    tauto
  obtain ⟨walls,nested,exposed⟩ := strip.exists_enclosing_order_of_balance (first := first) order absent
    (fun {p} pm => (low p pm).trans_lt (different.trans_eq high.symm)) balance
  let result : PartialWallOrder first word.get (partition.part i) := columns.symm ▸ walls
  have coord : result.coord = walls.coord := by
    dsimp [result]
    generalize partition.part i = cols at columns
    subst cols
    rfl
  have exposure {j : Fin word.length} {p : Gap word} {a : Bool} :
      result.Exposed (j.val % 2) (a,p) ↔ walls.Exposed (j.val % 2) (a,p) := by
    dsimp [result]
    generalize partition.part i = cols at columns
    subst cols
    rfl
  refine ⟨⟨result, ?_, ?_⟩⟩
  · intro p q pm qm _ above
    rw [coord]
    rcases Finset.mem_insert.mp (columns ▸ pm) with rfl | pMem <;>
      rcases Finset.mem_insert.mp (columns ▸ qm) with rfl | qMem
    · exact (lt_irrefl _ above).elim
    · exact (different.not_gt (by rwa [high,low _ qMem] at above)).elim
    · exact nested _ pMem
    · exact (above.ne ((low _ pMem).trans (low _ qMem).symm)).elim
  · intro j out p pm incident a
    exact exposure.mpr (exposed j (columns ▸ out) (columns ▸ pm) incident a)

/-- A gap supplies both ends of its child if all of that child's gaps
lie between its endpoints. -/
theorem _root_.MapFolding.RayFaceAccounting.CoveredCeilingChain.spans_of_contains_ends
    (chain : CoveredCeilingChain order injective g m)
    (checked : check (drawWord x height) = true)
    {i : Fin (m+1)} {p : Gap word} (member : chain.Owns i p)
    (bounds : ∀ q, chain.Owns i q →
      x (gapLeft word p) ≤ x (gapLeft word q) ∧ x (gapRight word q) ≤ x (gapRight word p)) :
    chain.Spans i p := by
  let child := (chain.component i).val.val
  have parentBounds := ((chain.component i).val.contains_iff_span checked
    (by
      have gap := ((chain.owns_iff_span_overlap checked).mp member).1
      exact (gapSegment_height order injective p).trans_lt (gap.trans_eq (gapSegment_height order injective g).symm))).mp member
  obtain ⟨l,insideL,left⟩ := child.spanLeft_attained
  obtain ⟨r,insideR,right⟩ := child.spanRight_attained
  obtain ⟨u, atLeft⟩ := (gapSegment_bijective order injective).surjective l.ofBelowHeight
  obtain ⟨v, atRight⟩ := (gapSegment_bijective order injective).surjective r.ofBelowHeight
  have atU : x (gapLeft word u) = child.spanLeft := (congrArg Segment.left atLeft).trans left
  have atV : x (gapRight word v) = child.spanRight := (congrArg Segment.right atRight).trans right
  have ownU : chain.Owns i u := by
    change (gapSegment order injective u).Within child.ofBelowHeight
    rw [atLeft]
    exact within_ofBelowHeight_iff.mpr insideL
  have ownV : chain.Owns i v := by
    change (gapSegment order injective v).Within child.ofBelowHeight
    rw [atRight]
    exact within_ofBelowHeight_iff.mpr insideR
  exact ⟨member,le_antisymm ((bounds u ownU).1.trans_eq atU) parentBounds.1,
    le_antisymm parentBounds.2 (atV.symm.trans_le (bounds v ownV).2)⟩

/-- Sufficient geometric bounds for every child at two lower heights
to have a spanning gap. -/
theorem _root_.MapFolding.RayFaceAccounting.CoveredCeilingChain.spans_of_two_levels
    (chain : CoveredCeilingChain order injective g m)
    (checked : check (drawWord x height) = true)
    {lo hi : Nat} (levels : ∀ p : Gap word, height (gapRun word p) < height (gapRun word g) →
      height (gapRun word p) = lo ∨ height (gapRun word p) = hi)
    (different : lo < hi)
    (spanning : ∀ q : Gap word, height (gapRun word q) = hi →
      ∃ p, (p = q ∨ height (gapRun word p) = lo ∧ GapOverlap x p q) ∧
        ∀ u, (u = q ∨ height (gapRun word u) = lo ∧ GapOverlap x u q) →
          x (gapLeft word p) ≤ x (gapLeft word u) ∧ x (gapRight word u) ≤ x (gapRight word p))
    (i : Fin (m+1)) : ∃ p, chain.Spans i p := by
  obtain ⟨q,member,shape⟩ := chain.two_level_child checked levels different i
  rcases shape with ⟨_,singleton⟩ | ⟨high,owns⟩
  · refine ⟨q,chain.spans_of_contains_ends checked member ?_⟩
    intro u own
    rw [(singleton _).mp own]
    exact ⟨le_rfl,le_rfl⟩
  · obtain ⟨p,h,bounds⟩ := spanning q high
    exact ⟨p,chain.spans_of_contains_ends checked ((owns _).mpr h) fun u own => bounds u ((owns _).mp own)⟩

private theorem no_cross_higher_ray (order : WordDrawingOrder x height)
    (injective : Function.Injective height) (checked : check (drawWord x height) = true)
    {p : Gap word} {j : Fin word.length} (ray : (word.get j).switchWalls = true)
    (higher : height (gapRun word p) ≤ height (gapRun word j.castSucc)) :
    ¬ InGap x (markerPoint j) p := by
  obtain ⟨color, reads⟩ : ∃ color, toRay (word.get j) = some color := by
    cases kind : word.get j
    · exact ⟨.north,rfl⟩
    · exact ⟨.south,rfl⟩
    · exact Bool.noConfusion ((congrArg Junction.switchWalls kind).symm.trans ray)
    · exact Bool.noConfusion ((congrArg Junction.switchWalls kind).symm.trans ray)
  obtain ⟨r,rm,atHeight,mark⟩ := drawWord_mark_of_order order reads
  have low := (gapSegment_height order injective p).trans_le (higher.trans_eq atHeight.symm)
  exact (gapSegment order injective p).no_cross_marker checked rm mark low

private theorem _root_.MapFolding.RayFaceAccounting.CoveredCeilingChain.spans_of_unit_or_ray_endpoints
    (chain : CoveredCeilingChain order injective g m)
    (checked : check (drawWord x height) = true)
    {lo hi : Nat} (levels : ∀ p : Gap word, height (gapRun word p) < height (gapRun word g) →
      height (gapRun word p) = lo ∨ height (gapRun word p) = hi)
    (different : lo < hi)
    (touches : ∀ q : Gap word, height (gapRun word q) = hi →
      ∃ p, height (gapRun word p) = lo ∧ GapOverlap x p q)
    (shape : ∀ q : Gap word, height (gapRun word q) = hi →
      x (gapRight word q) = x (gapLeft word q)+1 ∨
        ∃ j k : Fin word.length, (word.get j).switchWalls = true ∧ (word.get k).switchWalls = true ∧
          height (gapRun word j.castSucc) = hi ∧ height (gapRun word k.castSucc) = hi ∧
          x (gapLeft word q) = x (markerPoint j) ∧ x (gapRight word q) = x (markerPoint k))
    (i : Fin (m+1)) : ∃ p, chain.Spans i p := by
  apply chain.spans_of_two_levels checked levels different _ i
  intro q atQ
  rcases shape q atQ with unit | ⟨j,k,jRay,kRay,heightJ,heightK,leftAt,rightAt⟩
  · obtain ⟨p,lowP,inQ⟩ := touches q atQ
    refine ⟨p,Or.inr ⟨lowP,inQ⟩,?_⟩
    intro u kind
    have fits {v : Gap word} (near : GapOverlap x v q) :
        x (gapLeft word v) ≤ x (gapLeft word q) ∧ x (gapRight word q) ≤ x (gapRight word v) := by
      unfold GapOverlap at near
      omega
    rcases kind with rfl | ⟨lowU,inU⟩
    · exact fits inQ
    · have fitsP := fits inQ
      have fitsU := fits inU
      have overlap : GapOverlap x p u :=
        ⟨fitsP.1.trans_lt ((order.gaps q).trans_le fitsU.2),
          fitsU.1.trans_lt ((order.gaps q).trans_le fitsP.2)⟩
      have same : p = u := by
        by_contra ne
        exact DiagramCut.gap_run_ne_of_overlap order.gaps ne overlap (injective (lowP.trans lowU.symm))
      rw [same]
      exact ⟨le_rfl,le_rfl⟩
  · refine ⟨q,Or.inl rfl,?_⟩
    intro u kind
    rcases kind with rfl | ⟨lowU,inU⟩
    · exact ⟨le_rfl,le_rfl⟩
    · have left := no_cross_higher_ray order injective checked jRay
        (p := u) (lowU.trans_le (different.le.trans_eq heightJ.symm))
      have right := no_cross_higher_ray order injective checked kRay
        (p := u) (lowU.trans_le (different.le.trans_eq heightK.symm))
      unfold InGap at left right
      rw [← leftAt] at left
      rw [← rightAt] at right
      exact ⟨le_of_not_gt (fun h => left ⟨h,inU.2⟩),le_of_not_gt (fun h => right ⟨inU.1,h⟩)⟩

/-- Covered two-level components with unit terminal gaps and aligned
ray endpoints have compatible orders for all lower children. -/
theorem _root_.MapFolding.RayFaceAccounting.CoveredCeilingChain.two_level_orders
    (chain : CoveredCeilingChain order injective g m) (first : Bool)
    (stations : ∀ {p q}, IsStation word p → x p = x q → p = q)
    (checked : check (drawWord x height) = true)
    {lo hi : Nat} (levels : ∀ p : Gap word, height (gapRun word p) < height (gapRun word g) →
      height (gapRun word p) = lo ∨ height (gapRun word p) = hi)
    (different : lo < hi)
    (floor : RayRun word start n)
    (floorGaps : ∀ p : Gap word, height (gapRun word p) = lo ↔ p ∈ rayRunColumns word start n)
    (upperCovered : ∀ p : Gap word, height (gapRun word p) = hi → GapCovered x height p)
    (touches : ∀ q : Gap word, height (gapRun word q) = hi →
      ∃ p, height (gapRun word p) = lo ∧ GapOverlap x p q)
    (shape : ∀ q : Gap word, height (gapRun word q) = hi →
      x (gapRight word q) = x (gapLeft word q)+1 ∨
        ∃ j k : Fin word.length, (word.get j).switchWalls = true ∧ (word.get k).switchWalls = true ∧
          height (gapRun word j.castSucc) = hi ∧ height (gapRun word k.castSucc) = hi ∧
          x (gapLeft word q) = x (markerPoint j) ∧ x (gapRight word q) = x (markerPoint k)) :
    ∃ opposite : ∀ j k : Fin m, j.val + 1 = k.val →
        (chain.ray j).val.val % 2 ≠ (chain.ray k).val.val % 2,
      Nonempty (∀ i, (chain.partition first stations checked opposite).ChildOrder height i) := by
  have opposite := chain.opposite_contacts_of_spanning_children stations checked (by
    intro j _ _
    obtain ⟨p,_,left,right⟩ :=
      chain.spans_of_unit_or_ray_endpoints checked levels different touches shape j.succ
    exact ⟨p,left,right⟩)
  exact ⟨opposite,chain.child_orders_of_two_levels first stations checked levels different floor floorGaps
    upperCovered (fun q h => (touches q h).imp (fun p hp => ⟨(floorGaps p).mp hp.1,hp.2⟩)) opposite⟩

/-- A two-level covered component with cut-free ends and nonterminal
ports gives a spanning ceiling certificate for the soundness reduction. -/
theorem Blocks.exists_spanning_covered_ceiling_of_two_levels
    {first : Bool} (blocks : Blocks first x) {i : Fin (blocks.boundaries + 1)}
    (chain : CoveredCeilingChain order injective g m)
    (stations : ∀ {p q}, IsStation word p → x p = x q → p = q)
    (checked : check (drawWord x height) = true) (covered : GapCovered x height g)
    (columns : blocks.columns i = insert g chain.lowerColumns)
    (contacts : 0 < m)
    {lo hi : Nat} (levels : ∀ p : Gap word, height (gapRun word p) < height (gapRun word g) →
      height (gapRun word p) = lo ∨ height (gapRun word p) = hi)
    (different : lo < hi)
    (floor : RayRun word start n)
    (floorGaps : ∀ p : Gap word, height (gapRun word p) = lo ↔ p ∈ rayRunColumns word start n)
    (upperCovered : ∀ p : Gap word, height (gapRun word p) = hi → GapCovered x height p)
    (touches : ∀ q : Gap word, height (gapRun word q) = hi →
      ∃ p, height (gapRun word p) = lo ∧ GapOverlap x p q)
    (shape : ∀ q : Gap word, height (gapRun word q) = hi →
      x (gapRight word q) = x (gapLeft word q)+1 ∨
        ∃ j k : Fin word.length, (word.get j).switchWalls = true ∧ (word.get k).switchWalls = true ∧
          height (gapRun word j.castSucc) = hi ∧ height (gapRun word k.castSucc) = hi ∧
          x (gapLeft word q) = x (markerPoint j) ∧ x (gapRight word q) = x (markerPoint k))
    (noEndCuts : ∀ t : Fin (m + 1), (t = 0 ∨ t = Fin.last m) →
      ∀ j : Fin word.length, ¬ (chain.Owns t j.castSucc ∧ chain.Owns t j.succ))
    (turnPorts : ∀ j, IncidentCut chain.lowerColumns g j →
      portColumn g j ≠ 0 ∧ portColumn g j ≠ Fin.last word.length)
    (exterior : blocks.LowerPortsNonterminal chain i) :
    Nonempty (blocks.SpanningCoveredCeiling i order injective stations checked) := by
  obtain ⟨opposite,⟨children⟩⟩ := chain.two_level_orders first stations checked levels different
    floor floorGaps upperCovered touches shape
  refine ⟨⟨g,m,chain,covered,columns,opposite,?_,
    blocks.lowerPortsSpan_of_no_retained_end_cuts chain stations checked columns contacts noEndCuts exterior,
    children⟩⟩
  intro j incident contacts
  obtain ⟨start,finish⟩ := turnPorts j incident
  exact chain.nonterminal_turn_port_reaches_contact_of_no_end_cuts stations checked noEndCuts incident contacts start finish

end MapFolding.ComponentAssembly
