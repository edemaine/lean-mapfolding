import MapFolding.CeilingCutInduction
import MapFolding.CappedChain

/-! Assemble a stack from a left chain and a final run above the prefix. -/

namespace MapFolding.RayDiagram.Segment

/-- In a component whose overlapping intervals are nested, one
segment spans the whole component. -/
theorem exists_spanning_segment_of_nested_overlaps {runs : List Run} (valid : check runs = true) (s : Segment runs)
    (nested : ∀ a b : Segment runs, a.Within s → b.Within s → a.Overlaps b →
      (a.left ≤ b.left ∧ b.right ≤ a.right) ∨ (b.left ≤ a.left ∧ a.right ≤ b.right)) :
    ∃ p : Segment runs, p.Within s ∧ p.left = s.spanLeft ∧ p.right = s.spanRight := by
  obtain ⟨p, pm, longest⟩ := Finset.exists_max_image s.descendants
    (fun q => q.right - q.left) s.descendants_nonempty
  have owns := mem_descendants.mp pm
  have contained (q : Segment runs) (qm : q.Within s) : p.left ≤ q.left ∧ q.right ≤ p.right := by
    have connected : p.ConnectedBelow s.height q := ConnectedBelow.trans owns qm.symm
    have propagate {t : Segment runs} (path : Relation.ReflTransGen (OverlapsBelow s.height) p t)
        (below : t.height ≤ s.height) : p.left ≤ t.left ∧ t.right ≤ p.right := by
      induction path with
      | refl => exact ⟨le_rfl, le_rfl⟩
      | tail earlier edge ih =>
        obtain ⟨lo, hi⟩ := ih edge.1
        have part : _ := (show ConnectedBelow s.height p _ from ⟨owns.1, below, earlier.tail edge⟩).symm.trans owns
        have ov : p.Overlaps _ := ⟨lo.trans_lt edge.2.2.1, edge.2.2.2.trans_le hi⟩
        rcases nested p _ owns part ov with good | large
        · exact good
        · have width := longest _ (mem_descendants.mpr part)
          have length : p.left < p.right := p.nonempty valid
          omega
    exact propagate connected.2.2 qm.1
  obtain ⟨l, lm, left⟩ := s.spanLeft_attained
  obtain ⟨r, rm, right⟩ := s.spanRight_attained
  have bounds := span_bounds owns
  exact ⟨p, owns, le_antisymm ((contained l lm).1.trans_eq left) bounds.1,
    le_antisymm bounds.2 (right.symm.trans_le (contained r rm).2)⟩

end MapFolding.RayDiagram.Segment

namespace MapFolding.ComponentAssembly

open GluingCandidate RayDiagram RayDiagram.Segment RayFaceAccounting

/-- Every child has a spanning gap when its overlapping gaps have
nested horizontal intervals. -/
theorem CeilingSideChain.exists_spanning_gap_of_nested_overlaps
    {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
    {g : Gap word} {order : WordDrawingOrder x height} {injective : Function.Injective height}
    {cut : CeilingCut x g} {onLeft : Bool} {n : Nat}
    (chain : CeilingSideChain order injective cut onLeft n) (k : Fin (n + 1))
    (checked : check (drawWord x height) = true)
    (nested : ∀ p q : Gap word, chain.Owns k p → chain.Owns k q → GapOverlap x p q →
      (x (gapLeft word p) ≤ x (gapLeft word q) ∧ x (gapRight word q) ≤ x (gapRight word p)) ∨
        (x (gapLeft word q) ≤ x (gapLeft word p) ∧ x (gapRight word p) ≤ x (gapRight word q))) :
    ∃ p : Gap word, chain.Owns k p ∧
      x (gapLeft word p) = (chain.component k).spanLeft ∧
        x (gapRight word p) = (chain.component k).spanRight := by
  let s := (chain.component k).lower.val
  obtain ⟨p, own, lo, hi⟩ := s.ofBelowHeight.exists_spanning_segment_of_nested_overlaps checked
    (fun a b ownA ownB ov => by
      obtain ⟨u, rfl⟩ := (gapSegment_bijective order injective).2 a
      obtain ⟨v, rfl⟩ := (gapSegment_bijective order injective).2 b
      exact nested u v ownA ownB ov)
  obtain ⟨q, rfl⟩ := (gapSegment_bijective order injective).2 p
  exact ⟨q, own, lo.trans (spans_ofBelowHeight s).1, hi.trans (spans_ofBelowHeight s).2⟩

end MapFolding.ComponentAssembly

namespace MapFolding.ComponentAssembly

open GluingCandidate RayDiagram RayDiagram.Segment RayFaceAccounting
  StackAssembly TunnelInsertion

open RayChain in
private theorem capped_valley_prepend_east_of_left_chain
    {pre : List Run} {r : Run} {first : Bool}
    {x : WordPoint (RayDiagram.word (pre ++ [r])) → Nat}
    {height : RunIndex (RayDiagram.word (pre ++ [r])) → Nat}
    {order : WordDrawingOrder x height} {injective : Function.Injective height}
    {blocks : Blocks first x} {i : Fin (blocks.boundaries+1)}
    (stations : ∀ {s t}, IsStation (RayDiagram.word (pre ++ [r])) s → x s = x t → s = t)
    (checked : check (drawWord x height) = true)
    (drawn : drawWord x height = pre ++ [r]) (nonempty : pre ≠ [])
    (prefixOrders : CheckedComponentOrders (RayDiagram.word pre))
    (maximal : ∀ s : Segment (pre ++ [r]), s.run = r → s.IsTop)
    {last : Fin (RayDiagram.word (pre ++ [r])).length} (lastEnd : last.succ = Fin.last _)
    (before : last.val = (RayDiagram.word pre).length)
    (west : (RayDiagram.word (pre ++ [r])).get last = .west)
    (rootRun : (gapSegment order injective (Fin.last _)).run = r)
    {cut : CeilingCut x (Fin.last _)} {m : Nat}
    (chain : CeilingSideChain order injective cut true m)
    (phase : Nat) (alternates : ∀ k : Fin m, (chain.ray k).val.val % 2 = (phase+k.val)%2)
    (ends : cut.EndPorts chain blocks i phase)
    (sideCols : chain.columns = cut.sideColumns blocks i true)
    (all : ∀ p, p ∈ chain.columns ↔ p ≠ Fin.last _)
    (cutFree : ∀ j : Fin (RayDiagram.word (pre ++ [r])).length,
      ¬ (chain.Owns 0 j.castSucc ∧ chain.Owns 0 j.succ))
    {start : Fin (RayDiagram.word (pre ++ [r])).length} (atStart : start.castSucc = 0)
    (visible : VisibleToGap x height start (Fin.last _))
    (initialMax : ∀ p : Gap (RayDiagram.word (pre ++ [r])), p ≠ Fin.last _ →
      height (gapRun _ p) ≤ height (gapRun _ 0)) :
    let w := RayDiagram.word (pre ++ [r])
    ∃ layout : TunnelWallOrder first (Fin.cases .east w.get), layout.InitialWallsSameRegion ∧
      ∀ p ≠ Fin.last (w.length+1), InsideTunnel (wallInterval layout.wallRank p)
        (wallInterval layout.wallRank (Fin.last (w.length+1))) := by
  intro w
  let seg := gapSegment order injective
  let g := Fin.last w.length
  let partition := chain.partition first phase stations checked alternates
  let t := partition.index 0
  have actual : check (pre ++ [r]) = true := drawn ▸ checked
  have run : (Segment.ofColumn actual g).run = r := by
    have old := CeilingCut.cast_gapSegment_eq_ofColumn order injective actual drawn g
    have mapped : cast (congrArg Segment drawn) (seg g) = Segment.ofColumn actual g := by
      rw [old]
      congr 1
    have readRun {u v : List Run} (eq : u=v) (s : Segment u) :
        (cast (congrArg Segment eq) s).run = s.run := by cases eq; rfl
    exact (congrArg Segment.run mapped).symm.trans ((readRun drawn _).trans rootRun)
  have mem {p : Gap w} (own : chain.Owns 0 p) : p ∈ chain.columns :=
    chain.mem_columns.mpr ⟨0,own⟩
  have firstMem : (0 : Gap w) ∈ chain.columns := (all _).mpr (by
    intro eq
    have le := start.isLt
    have zero := congrArg Fin.val eq
    change 0 = w.length at zero
    change start.val < w.length at le
    omega)
  have rightMem : start.succ ∈ chain.columns := (all _).mpr (by
    intro eq
    have low := visible.2.2.1
    have same := ray_same_run start visible.1
    rw [same,eq] at low
    exact (lt_irrefl _ low))
  obtain ⟨s,left,_,aligned⟩ := chain.contact_indices_of_visible_ray checked
    ⟨atStart.symm ▸ firstMem,rightMem⟩ visible
  have tAt : t = s.castSucc := by
    have travel : goingRight w start.val = true := by
      have index : start.val = 0 := congrArg Fin.val atStart
      simp [index,goingRight]
    rw [leftTunnelColumn,travel,ite_eq_left rfl,atStart] at left
    exact left
  have firstPage : (phase+t.val)%2=0 := by
    have page := alternates s
    have parity := (RayStationStack.aligned_agree order injective stations checked
      visible.1 (chain.ray s).property.1 aligned).2
    have index : start.val = 0 := congrArg Fin.val atStart
    rw [tAt]
    simpa [index] using (parity.trans page).symm
  have lastMem : last.castSucc ∈ chain.columns :=
    (all _).mpr (fun eq => last.isLt.ne (congrArg Fin.val eq))
  have port := ends last (sideCols ▸ lastMem) (Or.inl rfl) (Or.inl (Or.inr lastEnd.symm))
  have lastOwner : chain.Owns 0 last.castSucc := port.1
  have lastPage : last.val % 2 = (phase+1)%2 := port.2
  have own (k : Fin (m+1)) (q : Gap w) : q ∈ partition.part k ↔ chain.Owns k q :=
    chain.mem_partition_part first phase stations checked alternates
  have under (k : Fin (m+1)) : (chain.component k).lower.val.ofBelowHeight.Within (seg g) := by
    obtain ⟨p,h⟩ := (gapSegment_bijective order injective).2 (chain.component k).lower.val.ofBelowHeight
    have atChild : chain.Owns k p := by
      change (seg p).Within (chain.component k).lower.val.ofBelowHeight
      rw [show seg p = _ from h]
      exact Within.refl _
    exact h ▸ ((chain.mem_columns_iff_within_side checked).mp
      (chain.mem_columns.mpr ⟨k,atChild⟩)).2.1
  have data (k : Fin (m+1)) : ∃ out : partition.ChildOrder height k,
      ∀ p ∈ partition.part k,
        (∀ q ∈ partition.part k, q ≠ p → height (gapRun w q) < height (gapRun w p)) →
        ∀ q ∈ partition.part k, q ≠ p →
          InsideTunnel (coordinateInterval out.order.coord q) (coordinateInterval out.order.coord p) := by
    obtain ⟨p,underRoof,low,component⟩ := partition.lower_component_columns k drawn actual
      (chain.component k).lower (under k) (own k)
    refine partition.exists_child_order_of_maximal_final_run_with_enclosure order injective drawn actual
      nonempty _ run maximal p underRoof low component (fun a am al => Or.inr ?_) prefixOrders
    have eq : a = last.castSucc := Fin.ext (al.trans before.symm)
    subst a
    have index (j : Fin (m+1)) := chain.index_eq_iff_owns (k := j) checked lastMem
    have kAt : k = 0 := ((index k).mpr ((own k _).mp am)).symm.trans ((index 0).mpr lastOwner)
    subst k
    exact fun j kept => (cutFree j ⟨(own _ _).mp kept.1,(own _ _).mp kept.2⟩).elim
  choose children enclosure using data
  have initialOwn : chain.Owns t 0 := (chain.index_eq_iff_owns checked firstMem).mp rfl
  have initialRoot : seg 0 = (chain.component t).lower.val.ofBelowHeight := by
    obtain ⟨q,atQ⟩ := (gapSegment_bijective order injective).2 (chain.component t).lower.val.ofBelowHeight
    have low : (seg q).height < (seg g).height := by
      rw [show seg q = _ from atQ]
      exact (mem_belowHeight.mp (chain.component t).lower.val.runMem).2
    have qNe : q ≠ g := fun eq => low.ne (congrArg (fun p => (seg p).height) eq)
    have high : (seg q).height ≤ (seg 0).height := by
      simpa only [seg,Segment.height,gapSegment_height] using initialMax q qNe
    have inside : (seg 0).Within (seg q) := by
      rw [show seg q = _ from atQ]
      exact initialOwn
    exact (inside.eq_of_height_eq checked (le_antisymm inside.height_le high)).trans atQ
  have orderedRoot (p : Gap w) (pm : p ∈ partition.part t) (ne : p ≠ 0) :
      InsideTunnel (coordinateInterval (children t).order.coord p)
        (coordinateInterval (children t).order.coord 0) := by
    apply enclosure t 0 ((own t _).mpr initialOwn) _ p pm ne
    intro q qm diff
    have within : (seg q).Within (seg 0) := initialRoot.symm ▸ (own t q).mp qm
    have low := lt_of_le_of_ne within.height_le (fun eq =>
      diff (gapSegment_injective order injective (within.eq_of_height_eq checked eq)))
    simpa only [seg,Segment.height,gapSegment_height] using low
  have expose (a : Bool) : (children 0).order.Exposed (last.val%2) (a,last.castSucc) := by
    intro j kept
    exact (cutFree j ⟨(own _ _).mp kept.1,(own _ _).mp kept.2⟩).elim
  let rays := List.ofFn (fun k : Fin m => if w.get (chain.ray k).val = .north
    then RayMatching.Ray.north else RayMatching.Ray.south)
  have size : rays.length = m := List.length_ofFn
  obtain ⟨strip,band,suffix⟩ := exists_order_with_ray_suffix_interval
    (first ^^ decide (phase%2=1)) rays t.val (by rw [size]; exact Nat.le_of_lt_succ t.isLt)
  have advance : partition.advance = RayChain.direction (first ^^ decide (phase%2=1)) rays := rfl
  generalize rays.length = size' at size strip band suffix
  subst size'
  let strip' : EndOrder m partition.advance True False := strip
  have bandLookup : ∀ i j : Fin (m+1), i < t → t ≤ j →
      (strip.rank i.val < strip.rank j.val ↔ strip.rank i.val < strip.rank t.val) :=
    fun i j before after => band i.val before j.val after (Nat.le_of_lt_succ j.isLt)
  exact partition.prepend_east_to_capped_chain order injective children all firstMem orderedRoot
    firstPage lastEnd west ((chain.index_eq_iff_owns checked lastMem).mpr lastOwner) lastPage
    expose strip' suffix bandLookup

/-- Assemble a drawing whose final run starts with an uncovered
ceiling over its entire prefix. A visible contact before the other
prefix junctions identifies a cut-free attaching child. -/
theorem exists_layout_of_left_chain_final_run
    {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
    (first : Bool) (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true)
    {pre : List Run} {r : Run} (drawing : drawWord x height = pre ++ [r])
    (nonempty : pre ≠ []) (prefixOrders : CheckedComponentOrders (RayDiagram.word pre))
    (maximalLast : ∀ s : Segment (pre ++ [r]), s.run = r → s.IsTop)
    {g : Gap word} (atRun : (gapSegment order injective g).run = r)
    (start : g.val = (RayDiagram.word pre).length + 1)
    (rightward : goingRight word g.val = true)
    {bound : Nat} (left : x (gapLeft word g) = 0) (right : bound < x (gapRight word g))
    (prior : ∀ p : Gap word, p.val < g.val →
      height (gapRun word p) < height (gapRun word g) ∧ x (gapRight word p) ≤ bound)
    (later : ∀ p : Gap word, g.val < p.val →
      gapRun word p = gapRun word g ∧ x (gapRight word g) ≤ x (gapLeft word p))
    (nested : ∀ p q : Gap word, p.val < g.val → q.val < g.val → GapOverlap x p q →
      (x (gapLeft word p) ≤ x (gapLeft word q) ∧ x (gapRight word q) ≤ x (gapRight word p)) ∨
        (x (gapLeft word q) ≤ x (gapLeft word p) ∧ x (gapRight word p) ≤ x (gapRight word q)))
    {j₀ : Fin word.length} (visible : VisibleToGap x height j₀ g)
    (junctions : ∀ j : Fin word.length, j.val + 1 < g.val →
      x (markerPoint j₀) < x (markerPoint j) ∨
        (x (markerPoint j₀) = x (markerPoint j) ∧ (word.get j).switchWalls = true)) :
    ∃ layout : TunnelWallOrder first word.get,
      (∀ p : Gap word, p.val < g.val →
        InsideTunnel (wallInterval layout.wallRank p) (wallInterval layout.wallRank g)) ∧
      (g = Fin.last word.length → ∀ (last begin : Fin word.length),
        last.succ = g → word.get last = .west → begin.castSucc = 0 → VisibleToGap x height begin g →
        (∀ p : Gap word, p ≠ g → height (gapRun word p) ≤ height (gapRun word 0)) →
        ∃ extended : TunnelWallOrder first (Fin.cases .east word.get), extended.InitialWallsSameRegion ∧
          ∀ p ≠ Fin.last (word.length+1), InsideTunnel (wallInterval extended.wallRank p)
            (wallInterval extended.wallRank (Fin.last (word.length+1)))) := by
  obtain ⟨blocks, top⟩ := exists_blocks first order injective stations checked
  let seg := gapSegment order injective
  have within (p : Gap word) (before : p.val < g.val) (touch : GapOverlap x p g) :
      (seg p).Within (seg g) := Within.of_overlap
    (by simpa only [seg, Segment.height, gapSegment_height] using (prior p before).1.le) touch
  have singleton (p : Gap word) (after : g.val < p.val) (q : Gap word) (ne : p ≠ q) :
      ¬ GapOverlap x p q := by
    intro ov
    by_cases before : q.val < g.val
    · exact (ov.1.not_ge ((prior q before).2.trans (right.le.trans (later p after).2)))
    · have same : gapRun word q = gapRun word g := by
        rcases eq_or_lt_of_le (Nat.le_of_not_gt before) with eq | beyond
        · exact congrArg (gapRun word) (Fin.ext eq.symm)
        · exact (later q beyond).1
      exact DiagramCut.gap_run_ne_of_overlap order.gaps ne ov ((later p after).1.trans same.symm)
  have unique (p : Gap word) (after : g.val < p.val) (q : Gap word)
      (same : blocks.index p = blocks.index q) : p = q := by
    have walk := overlap_walk_of_same_top order injective checked ((top p q).mp same)
    clear same
    induction walk with
    | refl => rfl
    | tail _ edge ih =>
      rw [← ih] at edge
      by_contra different
      exact singleton p after _ different edge
  let cut : CeilingCut x g := ⟨bound, ⟨left ▸ Nat.zero_le bound, right⟩, fun p ne => by
    rcases lt_or_gt_of_ne (fun eq => ne (Fin.ext eq)) with before | after
    · exact Or.inl (prior p before).2
    · exact Or.inr (right.trans_le (later p after).2)⟩
  have touches (p : Gap word) (before : p.val < g.val) : GapOverlap x p g :=
    ⟨(order.gaps p).trans_le (prior p before).2 |>.trans right,
      by rw [left]; exact Nat.zero_lt_of_lt (order.gaps p)⟩
  have member (p : Gap word) : p ∈ blocks.columns (blocks.index g) ↔ p.val ≤ g.val := by
    rw [blocks.mem_columns]
    constructor
    · intro same
      exact Nat.le_of_not_gt (fun after => (ne_of_gt after) (congrArg Fin.val (unique p after g same.symm)))
    · intro before
      rcases eq_or_lt_of_le before with eq | early
      · rw [show p = g from Fin.ext eq]
      · exact ((top p g).mpr
          (topComponent_eq_of_within checked ((within p early (touches p early)).trans
            (within_topComponent checked (seg g))))).symm
  have gm := (member g).mpr le_rfl
  have highest (p : Gap word) (pm : p ∈ blocks.columns (blocks.index g)) (ne : p ≠ g) :
      height (gapRun word p) < height (gapRun word g) :=
    (prior p (lt_of_le_of_ne ((member p).mp pm) (fun eq => ne (Fin.ext eq)))).1
  have before_of_low (p : Gap word) (low : height (gapRun word p) < height (gapRun word g)) :
      p.val < g.val := by
    by_contra! late
    rcases eq_or_lt_of_le late with same | after
    · exact low.ne (congrArg (height ∘ gapRun word) (Fin.ext same.symm))
    · exact low.ne (congrArg height (later p after).1)
  have low₀ := visible.2.2.1
  have low₁ : height (gapRun word j₀.succ) < height (gapRun word g) := by
    rwa [← ray_same_run j₀ visible.1]
  have memSide (p : Gap word) (before : p.val < g.val) : p ∈ cut.sideColumns blocks (blocks.index g) true :=
    cut.mem_sideColumns.mpr ⟨(member p).mpr before.le, fun eq => before.ne (congrArg Fin.val eq),
      by simpa [cut] using (prior p before).2⟩
  have early₀ := before_of_low j₀.castSucc low₀
  have early₁ := before_of_low j₀.succ low₁
  obtain ⟨side, _⟩ := cut.exists_side_owner checked
    (show (seg j₀.castSucc).height < (seg g).height by
      simpa only [seg, Segment.height, gapSegment_height] using low₀)
    (within _ early₀ (touches _ early₀)) (onLeft := true) (by simpa [cut] using (prior _ early₀).2)
  obtain ⟨n, ⟨chain⟩⟩ := blocks.exists_ceiling_side_chain cut order injective stations checked
    gm highest true ⟨side⟩
  have colEq := chain.columns_eq_sideColumns cut checked top gm highest
  obtain ⟨k, contact⟩ := chain.contact_of_visible_ray checked
    ⟨colEq.symm ▸ memSide _ early₀, colEq.symm ▸ memSide _ early₁⟩ visible
  have minContact : (chain.component 0).spanRight ≤ x (markerPoint j₀) := by
    let z : Fin n := ⟨0, Nat.zero_lt_of_lt k.isLt⟩
    have atZero := chain.leftEnd z
    change (chain.component 0).spanRight = x (markerPoint (chain.ray z).val) at atZero
    rw [atZero, contact]
    exact chain.ray_abscissa_strictMono.monotone (show z ≤ k from Nat.zero_le k.val)
  have cutFree (j : Fin word.length) : ¬ (chain.Owns 0 j.castSucc ∧ chain.Owns 0 j.succ) := by
    rintro ⟨ownL, ownR⟩
    have priorR := before_of_low j.succ (chain.gap_is_lower ownR)
    have capL := (chain.owner_bounds ownL).2.trans minContact
    have capR := (chain.owner_bounds ownR).2.trans minContact
    rcases junctions j priorR with far | ⟨same, ray⟩
    · rcases marker_at_end_of_incident_gap (x := x) (g := j.castSucc) (j := j) (Or.inl rfl) with atL | atR
      · exact far.not_ge (atL.trans_le ((order.gaps j.castSucc).le.trans capL))
      · exact far.not_ge (atR.trans_le capL)
    · have onRight := congrArg x (adjacent_ray_gaps j ray).2
      have width := order.gaps (rightTunnelColumn word j)
      have cap : x (gapRight word (rightTunnelColumn word j)) ≤ x (markerPoint j₀) := by
        cases dir : goingRight word j.val <;> simp [rightTunnelColumn, dir, capL, capR]
      exact width.not_ge (onRight.trans same.symm ▸ cap)
  have align (j : Fin word.length) (cross : blocks.index j.castSucc ≠ blocks.index j.succ)
      (port : blocks.index (leftTunnelColumn word j) = blocks.index g ∨
        blocks.index (rightTunnelColumn word j) = blocks.index g) : j.castSucc = g := by
    have jSide : j.castSucc.val ≤ g.val ∨ j.succ.val ≤ g.val := by
      rcases port with port | port
      · have mem := (member _).mp (blocks.mem_columns.mpr port.symm)
        cases dir : goingRight word j.val <;> simp [leftTunnelColumn, dir] at mem <;> tauto
      · have mem := (member _).mp (blocks.mem_columns.mpr port.symm)
        cases dir : goingRight word j.val <;> simp [rightTunnelColumn, dir] at mem <;> tauto
    have notBoth : ¬ (j.castSucc.val ≤ g.val ∧ j.succ.val ≤ g.val) :=
      fun both => cross ((blocks.mem_columns.mp ((member _).mpr both.1)).symm.trans
        (blocks.mem_columns.mp ((member _).mpr both.2)))
    apply Fin.ext
    have successor : j.succ.val = j.castSucc.val + 1 := rfl
    omega
  have rightDir (j : Fin word.length) (eq : j.castSucc = g) : goingRight word j.val = true :=
    congrArg (fun p : Gap word => goingRight word p.val) eq ▸ rightward
  have alignLeft {j : Fin word.length} (cross : blocks.index j.castSucc ≠ blocks.index j.succ)
      (enter : blocks.index (rightTunnelColumn word j) = blocks.index g) :
      x (gapLeft word g) = x (markerPoint j) := by
    have eq := align j cross (Or.inr enter)
    simp only [rightTunnelColumn, rightDir j eq, ↓reduceIte] at enter
    exact (cross (eq ▸ enter.symm)).elim
  have alignRight {j : Fin word.length} (cross : blocks.index j.castSucc ≠ blocks.index j.succ)
      (exit : blocks.index (leftTunnelColumn word j) = blocks.index g) :
      x (gapRight word g) = x (markerPoint j) := by
    have eq := align j cross (Or.inl exit)
    have point := congrArg x (adjacent_ray_gaps j (blocks.atBoundary j cross).1).1
    simpa only [leftTunnelColumn, rightDir j eq, ↓reduceIte, eq] using point
  have result : blocks.HasCheckedComponentOrder order injective (blocks.index g) := by
    let chainDir : CeilingSideChain order injective cut (goingRight word g.val) n := rightward.symm ▸ chain
    have spans (t : Fin (n+1)) : ∃ p : Gap word,
        x (gapLeft word p) = (chainDir.component t).spanLeft ∧
          x (gapRight word p) = (chainDir.component t).spanRight := by
      obtain ⟨p, _, lo, hi⟩ := chainDir.exists_spanning_gap_of_nested_overlaps t checked
        (fun p q lp lq => nested p q
          (before_of_low p (chainDir.gap_is_lower lp))
          (before_of_low q (chainDir.gap_is_lower lq)))
      exact ⟨p, lo, hi⟩
    have free (j : Fin word.length) :
        let k : Fin (n + 1) := if goingRight word g.val then 0 else Fin.last n
        ¬ (chainDir.Owns k j.castSucc ∧ chainDir.Owns k j.succ) := by
      have carry {b b' : Bool} (eq : b = b')
          (ch : CeilingSideChain order injective cut b n)
          (empty : ∀ j : Fin word.length, let k : Fin (n + 1) := if b then 0 else Fin.last n
            ¬ (ch.Owns k j.castSucc ∧ ch.Owns k j.succ)) :
          let k : Fin (n + 1) := if b' then 0 else Fin.last n
          ¬ ((eq ▸ ch).Owns k j.castSucc ∧ (eq ▸ ch).Owns k j.succ) := by
        subst b'
        exact empty j
      exact carry rightward.symm chain cutFree
    obtain ⟨shape, readPre⟩ := blocks.exists_final_run_certificate_of_cut_free_end stations checked top
      drawing nonempty maximalLast atRun start cut gm highest chainDir (fun t _ _ => spans t) free
      alignLeft alignRight
    exact blocks.hasCheckedComponentOrder_of_final_run_prefix_orders stations checked top shape
      (readPre.symm ▸ prefixOrders)
  have components (i : Fin (blocks.boundaries + 1)) : blocks.HasCheckedComponentOrder order injective i := by
    by_cases main : i = blocks.index g
    · exact main ▸ result
    · apply blocks.hasCheckedComponentOrder_of_no_retained_cuts order injective stations checked top
      intro j ⟨jm, km⟩
      have late : g.val < j.castSucc.val := by
        by_contra! early
        exact main ((blocks.mem_columns.mp jm).trans (blocks.mem_columns.mp ((member _).mpr early)).symm)
      exact Fin.castSucc_lt_succ.ne (unique _ late _ ((blocks.mem_columns.mp jm).symm.trans (blocks.mem_columns.mp km)))
  choose localOrder properties using components
  obtain ⟨layout, nesting, _⟩ := blocks.exists_layout_of_local_wall_orders injective localOrder (by
    intro j k parity jCross kCross same
    exact (properties (blocks.index (rightTunnelColumn word j))).2 parity jCross kCross rfl same.symm)
  refine ⟨layout, (fun p before => nesting p g (prior p before).1 (touches p before)), ?_⟩
  intro terminal last begin lastEnd west atStart visible initialMax
  have all (p : Gap word) : p ∈ chain.columns ↔ p ≠ g := by
    rw [colEq]
    exact ⟨fun pm => (cut.mem_sideColumns.mp pm).2.1, fun ne => memSide p (by
      have le := p.isLt
      have different := Fin.val_injective.ne ne
      rw [terminal] at different ⊢
      change p.val ≠ word.length at different
      change p.val < word.length
      omega)⟩
  have before : last.val = (RayDiagram.word pre).length := by
    have value := congrArg Fin.val lastEnd
    change last.val+1 = g.val at value
    omega
  obtain ⟨phase,alternates,ends⟩ := blocks.phase_and_end_ports order injective stations checked top
    cut gm highest chain (fun t _ _ => by
      obtain ⟨p,_,lo,hi⟩ := chain.exists_spanning_gap_of_nested_overlaps t checked
        (fun p q lp lq => nested p q
          (before_of_low p (chain.gap_is_lower lp)) (before_of_low q (chain.gap_is_lower lq)))
      exact ⟨p,lo,hi⟩) cutFree alignLeft alignRight
  have wordEq := (word_drawWord_of_order order).symm.trans (congrArg RayDiagram.word drawing)
  subst g
  subst word
  exact capped_valley_prepend_east_of_left_chain stations checked drawing nonempty prefixOrders
    maximalLast lastEnd before west atRun chain phase alternates ends colEq all cutFree atStart visible initialMax


/-- A highest final run with the stated component orders gives a stack. -/
theorem flatFoldable_of_left_chain_final_run
    {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
    (first : Bool) (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true)
    {pre : List Run} {r : Run} (drawing : drawWord x height = pre ++ [r])
    (nonempty : pre ≠ []) (prefixOrders : CheckedComponentOrders (RayDiagram.word pre))
    (maximalLast : ∀ s : Segment (pre ++ [r]), s.run = r → s.IsTop)
    {g : Gap word} (atRun : (gapSegment order injective g).run = r)
    (start : g.val = (RayDiagram.word pre).length + 1)
    (rightward : goingRight word g.val = true)
    {bound : Nat} (left : x (gapLeft word g) = 0) (right : bound < x (gapRight word g))
    (prior : ∀ p : Gap word, p.val < g.val →
      height (gapRun word p) < height (gapRun word g) ∧ x (gapRight word p) ≤ bound)
    (later : ∀ p : Gap word, g.val < p.val →
      gapRun word p = gapRun word g ∧ x (gapRight word g) ≤ x (gapLeft word p))
    (nested : ∀ p q : Gap word, p.val < g.val → q.val < g.val → GapOverlap x p q →
      (x (gapLeft word p) ≤ x (gapLeft word q) ∧ x (gapRight word q) ≤ x (gapRight word p)) ∨
        (x (gapLeft word q) ≤ x (gapLeft word p) ∧ x (gapRight word p) ≤ x (gapRight word q)))
    {j₀ : Fin word.length} (visible : VisibleToGap x height j₀ g)
    (junctions : ∀ j : Fin word.length, j.val + 1 < g.val →
      x (markerPoint j₀) < x (markerPoint j) ∨
        (x (markerPoint j₀) = x (markerPoint j) ∧ (word.get j).switchWalls = true)) :
    FlatFoldable (Assignment.fromJunctions first word.get) := by
  obtain ⟨layout, _⟩ := exists_layout_of_left_chain_final_run first order injective stations checked drawing
    nonempty prefixOrders maximalLast atRun start rightward left right prior later nested visible junctions
  exact (flatFoldable_iff_tunnelWallOrder first word.get).mpr ⟨layout⟩

end MapFolding.ComponentAssembly
