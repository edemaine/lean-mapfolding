import MapFolding.CeilingCutInduction
import MapFolding.CappedChain

/-! Assemble a static stack from the positioned two-turn valley drawing.
The final run is above the prefix and extends past its right edge. -/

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
private theorem exists_layout_of_left_chain_final_run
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

namespace MapFolding.GluingCandidate

open RayDiagram RayDiagram.Segment RayMatching ComponentAssembly RayFaceAccounting

private theorem positioned_valley_nested {runs : List Run} (valid : check runs = true)
    {p : Mark} {rest bottom : List Mark} {y : Nat}
    (sub : (p :: rest).Sublist bottom) (positive : 0 < p.1) (before : p.1 < y)
    {s t : Segment runs}
    (first : s.run = ⟨p.1-1, y, 1, p :: rest⟩)
    (second : t.run = ⟨y, 0, 0, bottom.reverse⟩)
    (overlap : s.Overlaps t) :
    (s.left ≤ t.left ∧ t.right ≤ s.right) ∨ (t.left ≤ s.left ∧ s.right ≤ t.right) := by
  have sorted (q : Run) (mem : q ∈ runs) : q.wellOrdered = true :=
    List.all_eq_true.mp (ordered_of_check valid) q mem
  have sOrdered := sorted s.run s.runMem
  have tOrdered := sorted t.run t.runMem
  obtain ⟨leftS, rightS⟩ := s.run.segment_endpoints_mem s.segmentMem
  have pAtA : p.1 ∈ s.run.points := by
    rw [first]
    simp [Run.points]
  have transfer (n : Nat) (mem : n ∈ s.run.points) : n = p.1-1 ∨ n ∈ t.run.points := by
    rw [first, Run.points] at mem
    rw [second, Run.points]
    rcases List.mem_cons.mp mem with rfl | restMem
    · exact Or.inl rfl
    · rcases List.mem_append.mp restMem with xMark | atEnd
      · obtain ⟨m, hm, rfl⟩ := List.mem_map.mp xMark
        exact Or.inr (List.mem_cons_of_mem _ (List.mem_append_left _ <|
          List.mem_map_of_mem (List.mem_reverse.mpr (sub.subset hm))))
      · exact Or.inr ((List.mem_singleton.mp atEnd).symm ▸ List.mem_cons_self)
  have bounded : p.1-1 ≤ s.left := by
    have atStart : s.run.left = p.1-1 := by
      rw [first]
      exact Nat.min_eq_left (by dsimp; omega)
    exact atStart ▸ (s.bounds valid).1
  have noRight : ¬ (t.left < s.right ∧ s.right < t.right) := by
    rcases transfer _ rightS with init | hm
    · exact ((s.nonempty valid).not_ge (init.symm ▸ bounded)).elim
    · exact t.run.no_point_inside_segment tOrdered t.segmentMem hm
  rcases transfer _ leftS with init | hm
  · have width := s.nonempty valid
    have firstWidth : s.right ≤ p.1 := by
      by_contra! beyond
      exact s.run.no_point_inside_segment sOrdered s.segmentMem pAtA ⟨by omega, beyond⟩
    unfold Segment.Overlaps at overlap
    omega
  · have noLeft := t.run.no_point_inside_segment tOrdered t.segmentMem hm
    unfold Segment.Overlaps at overlap
    omega

end MapFolding.GluingCandidate

namespace MapFolding.GluingCandidate

open RayDiagram RayDiagram.Segment RayMatching ComponentAssembly RayFaceAccounting RayStationStack

/-- The positioned valley gives a flat fold when the lower two runs
share the upper run's marks and the last run extends beyond both. -/
theorem exists_layout_of_positioned_valley_with_capped_east (first : Bool)
    (p : Mark) (rest bottom extra : List Mark) (y finish : Nat)
    (sub : (p :: rest).Sublist bottom)
    (bounds : ∀ m ∈ bottom, 3 ≤ m.1 ∧ m.1 < y ∧ m.1 % 3 = 0)
    (bottomFirst : ∃ m ∈ bottom, m.1 = 3)
    (far : ∀ m ∈ extra, y < m.1) (endFar : y < finish)
    (valid : check [⟨p.1-1,y,1,p :: rest⟩, ⟨y,0,0,bottom.reverse⟩, ⟨0,finish,2,extra⟩] = true) :
    let w := word [⟨p.1-1,y,1,p :: rest⟩, ⟨y,0,0,bottom.reverse⟩, ⟨0,finish,2,extra⟩]
    (∃ layout : TunnelWallOrder first w.get, extra = [] → ∀ q : Gap w, q ≠ Fin.last w.length →
      InsideTunnel (wallInterval layout.wallRank q) (wallInterval layout.wallRank (Fin.last w.length))) ∧
    (extra = [] → ∃ layout : TunnelWallOrder first (Fin.cases .east w.get), layout.InitialWallsSameRegion ∧
      ∀ q ≠ Fin.last (w.length+1), InsideTunnel (wallInterval layout.wallRank q)
        (wallInterval layout.wallRank (Fin.last (w.length+1)))) := by
  let a : Run := ⟨p.1-1,y,1,p :: rest⟩
  let b : Run := ⟨y,0,0,bottom.reverse⟩
  let c : Run := ⟨0,finish,2,extra⟩
  let pre := [a,b]
  let full := pre ++ [c]
  let w := word full
  change (∃ layout : TunnelWallOrder first w.get, extra = [] → ∀ q : Gap w, q ≠ Fin.last w.length →
      InsideTunnel (wallInterval layout.wallRank q) (wallInterval layout.wallRank (Fin.last w.length))) ∧
    (extra = [] → ∃ layout : TunnelWallOrder first (Fin.cases .east w.get), layout.InitialWallsSameRegion ∧
      ∀ q ≠ Fin.last (w.length+1), InsideTunnel (wallInterval layout.wallRank q)
        (wallInterval layout.wallRank (Fin.last (w.length+1))))
  change check full = true at valid
  obtain ⟨x, h, order, injective, stations, drawn⟩ := exists_indexed_drawing_of_check valid
  change drawWord x h = full at drawn
  have checked : check (drawWord x h) = true := drawn.symm ▸ valid
  let seg := gapSegment order injective
  let raw (q : Gap w) := Segment.ofColumn valid q
  have transport {w : List Junction} {rs : List Run} {xs : WordPoint w → Nat} {hs : RunIndex w → Nat}
      (ord : WordDrawingOrder xs hs) (inj : Function.Injective hs) (eq : drawWord xs hs = rs)
      (valid : check rs = true) (q : Gap w) :
      cast (congrArg Segment eq) (gapSegment ord inj q) =
        Segment.ofColumn valid
          (q.cast (congrArg (·.length + 1) ((word_drawWord_of_order ord).symm.trans (congrArg word eq)))) := by
    subst rs
    exact gapSegment_eq_ofColumn ord inj valid q
  have carry (q : Gap w) : cast (congrArg Segment drawn) (seg q) = raw q := by
    rw [transport order injective drawn valid q]
    congr 1
  have unchanged {rs ts : List Run} (eq : rs = ts) (s : Segment rs) :
      let t := cast (congrArg Segment eq) s
      t.run = s.run ∧ t.left = s.left ∧ t.right = s.right ∧
        t.traversalEndpoints = s.traversalEndpoints := by cases eq; exact ⟨rfl,rfl,rfl,rfl⟩
  have read (q : Gap w) :
      (raw q).height = h (gapRun w q) ∧ (raw q).left = x (gapLeft w q) ∧
        (raw q).right = x (gapRight w q) ∧ (raw q).run = (seg q).run ∧
        (raw q).traversalEndpoints = (x q.castSucc, x q.succ) := by
    have same := unchanged drawn (seg q)
    dsimp only at same
    rw [carry q] at same
    exact ⟨(congrArg Run.height same.1).trans (gapSegment_height order injective q),
      same.2.1, same.2.2.1, same.1, same.2.2.2.trans (gapSegment_traversalEndpoints order injective checked q)⟩
  have maxLast (s : Segment full) (run : s.run = c) : s.IsTop := by
    intro t owns
    have bounded : t.height ≤ 2 := by
      have cases : t.run = a ∨ t.run = b ∨ t.run = c := by
        have mem := t.runMem
        simpa [full, pre] using mem
      rcases cases with eq | eq | eq <;> simp [Segment.height, eq, a, b, c]
    have atC : s.height = 2 := congrArg Run.height run
    exact owns.eq_of_height_eq valid (le_antisymm owns.height_le (atC.symm ▸ bounded))
  have preValid : check pre = true := check_prefix_of_maximal_final_run valid (by simp [pre]) maxLast
  have length : (word pre).length + 1 ≤ w.length := by simp [w, full, pre, word, a, b, c]
  let g : Gap w := ⟨(word pre).length+1, by omega⟩
  have firstData := Segment.ofColumn_first_of_final_run (pre := pre) (r := c)
    (by simp [pre]) valid g rfl
  have gRun : (raw g).run = c := firstData.1
  have gHeight : h (gapRun w g) = 2 := (read g).1.symm.trans (congrArg Run.height gRun)
  have cForward : c.forward = true := by simpa [c, Run.forward] using Nat.zero_lt_of_lt endFar
  have gLeft : x (gapLeft w g) = 0 := by
    exact (read g).2.1.symm.trans (by
      have endpoints := firstData.2
      change (raw g).traversalEndpoints = _ at endpoints
      simp only [Segment.traversalEndpoints, gRun, cForward, ↓reduceIte] at endpoints
      exact congrArg Prod.fst endpoints)
  have gRight : y < x (gapRight w g) := by
    have endpoints := firstData.2
    change (raw g).traversalEndpoints = _ at endpoints
    simp only [Segment.traversalEndpoints, gRun, cForward, ↓reduceIte] at endpoints
    have hi : (raw g).right = (c.marks.head?.map Prod.fst).getD c.finish :=
      congrArg Prod.snd endpoints
    rw [← (read g).2.2.1, hi]
    cases extra with
    | nil => exact endFar
    | cons m rest => exact far m List.mem_cons_self
  have direction : goingRight w g.val = true := by
    have ep := (read g).2.2.2.2
    simp only [Segment.traversalEndpoints, gRun, cForward, ↓reduceIte] at ep
    cases dir : goingRight w g.val
    · have startAt : (raw g).left = x g.castSucc := congrArg Prod.fst ep
      have finishAt : (raw g).right = x g.succ := congrArg Prod.snd ep
      have width := (raw g).nonempty valid
      have wrongL := (read g).2.1
      have wrongR := (read g).2.2.1
      simp [gapLeft, gapRight, dir] at wrongL wrongR
      omega
    · rfl
  have earlier (q : Gap w) (before : q.val < g.val) : (raw q).run = a ∨ (raw q).run = b := by
    let z : Gap (word pre) := ⟨q.val, before⟩
    have old := Segment.ofColumn_ofPrefix preValid valid z q rfl
    have mem : (raw q).run ∈ pre := congrArg Segment.run old ▸ (Segment.ofColumn preValid z).runMem
    simpa [pre] using mem
  have afterRun (q : Gap w) (after : g.val < q.val) : (raw q).run = c := by
    rcases List.mem_append.mp (raw q).runMem with earlier | last
    · have tooEarly := Segment.column_index_le_of_run_mem_prefix preValid valid
        (Nat.le_of_succ_le length) q earlier
      dsimp [g] at after
      omega
    · exact List.mem_singleton.mp last
  have prior (q : Gap w) (before : q.val < g.val) :
      h (gapRun w q) < h (gapRun w g) ∧ x (gapRight w q) ≤ y := by
    have bound := ((raw q).bounds valid).2
    rw [← (read q).1, ← (read q).2.2.1, gHeight]
    have pBound := bounds p (sub.subset List.mem_cons_self)
    rcases earlier q before with eq | eq
    · rw [eq] at bound
      exact ⟨by simp [Segment.height, eq, a],
        bound.trans_eq (max_eq_right (by dsimp [a]; omega) : a.right = y)⟩
    · rw [eq] at bound
      exact ⟨by simp [Segment.height, eq, b], bound.trans_eq (max_eq_left (Nat.zero_le y))⟩
  have later (q : Gap w) (after : g.val < q.val) :
      gapRun w q = gapRun w g ∧ x (gapRight w g) ≤ x (gapLeft w q) := by
    have same : (raw q).run = (raw g).run := (afterRun q after).trans gRun.symm
    have level := congrArg Run.height same
    change (raw q).height = (raw g).height at level
    refine ⟨injective ((read q).1.symm.trans (level.trans (read g).1)), ?_⟩
    have different :
        ((raw q).left, (raw q).right) ≠ ((raw g).left, (raw g).right) := by
      intro eq
      have ep : (raw q).traversalEndpoints = (raw g).traversalEndpoints := by
        simp only [Segment.traversalEndpoints, same, (Prod.mk.inj eq).1, (Prod.mk.inj eq).2]
      have equal := Segment.eq_of_traversalData (RunConditions.of_check valid) level ep
      exact after.ne (congrArg Fin.val (Segment.ofColumn_injective valid equal)).symm
    have separate := (raw q).run.segments_separated
      (List.all_eq_true.mp (ordered_of_check valid) _ (raw q).runMem)
      (raw q).segmentMem (same.symm ▸ (raw g).segmentMem) different
    have width := (raw q).nonempty valid
    rw [(read q).2.1, (read q).2.2.1, (read g).2.1, (read g).2.2.1] at separate
    rcases separate with early | late
    · rw [gLeft] at early
      exact (Nat.not_lt_zero _ (width.trans_le ((read q).2.2.1.trans_le early))).elim
    · exact late
  have nested (q t : Gap w) (qBefore : q.val < g.val) (tBefore : t.val < g.val) (ov : GapOverlap x q t) :
      (x (gapLeft w q) ≤ x (gapLeft w t) ∧ x (gapRight w t) ≤ x (gapRight w q)) ∨
        (x (gapLeft w t) ≤ x (gapLeft w q) ∧ x (gapRight w q) ≤ x (gapRight w t)) := by
    have overlap : (raw q).Overlaps (raw t) := by
      unfold Segment.Overlaps
      rw [(read q).2.1, (read q).2.2.1, (read t).2.1, (read t).2.2.1]
      exact ov
    have sameRun (same : (raw q).run = (raw t).run) :
        ((raw q).left ≤ (raw t).left ∧ (raw t).right ≤ (raw q).right) := by
      have level : (raw q).height = (raw t).height := congrArg Run.height same
      have connected := Within.of_overlap level.le overlap
      rw [connected.eq_of_height_eq valid level]
      exact ⟨le_rfl, le_rfl⟩
    rw [← (read q).2.1, ← (read q).2.2.1, ← (read t).2.1, ← (read t).2.2.1]
    have pBound := bounds p (sub.subset List.mem_cons_self)
    rcases earlier q qBefore with qa | qb <;> rcases earlier t tBefore with ta | tb
    · exact Or.inl (sameRun (qa.trans ta.symm))
    · exact positioned_valley_nested valid sub (by omega) pBound.2.1 qa tb overlap
    · exact (positioned_valley_nested valid sub (by omega) pBound.2.1 ta qb overlap.symm).symm
    · exact Or.inl (sameRun (qb.trans tb.symm))
  have part₀ : 3 < y := by
    obtain ⟨m, mem, eq⟩ := bottomFirst
    exact eq ▸ (bounds m mem).2.1
  have firstVisible : ∃ j : Fin w.length, VisibleToGap x h j g ∧ x (markerPoint j) = 3 := by
    have origin {r : Run} (mem : r ∈ full) {m : Mark} (marked : m ∈ r.marks)
        (atX : m.1 = 3) (low : r.height < 2)
        (clear : ∀ t ∈ full, r.height < t.height → t.height < 2 → 3 < t.left) :
        ∃ j : Fin w.length, VisibleToGap x h j g ∧ x (markerPoint j) = 3 := by
      obtain ⟨j, label, ray, level, found⟩ := drawWord_mark_origin_of_order order (drawn.symm ▸ mem) marked
      have point : x (markerPoint j) = 3 := (congrArg Prod.fst found).symm.trans atX
      refine ⟨j, ⟨(switchWalls_eq_isRay j).trans (by simp [ray]), ?_, ?_, ?_⟩, point⟩
      · unfold InGap
        rw [point, gLeft]
        exact ⟨by decide, part₀.trans gRight⟩
      · rw [← level, gHeight]
        exact low
      · rintro ⟨k, kh₁, kh₂, cover, _⟩
        obtain ⟨t, tm, th, tl, _⟩ := drawWord_run_of_gap_of_order order.gaps injective k
        have outside := clear t (drawn ▸ tm)
          ((level.trans_lt kh₁).trans_eq th.symm) (th.trans_lt (kh₂.trans_eq gHeight))
        exact outside.not_ge ((tl.trans_le cover).trans_eq point)
    have pBound := bounds p (sub.subset List.mem_cons_self)
    by_cases firstAt : p.1 = 3
    · exact origin (r := a) (m := p) (by simp [full,pre]) (by simp [a]) firstAt (by change 1 < 2; decide)
        (fun t _ lo hi => (by change 1 < t.height at lo; omega : False).elim)
    · obtain ⟨m, mem, atX⟩ := bottomFirst
      apply origin (r := b) (m := m) (by simp [full,pre]) (List.mem_reverse.mpr mem) atX (by change 0 < 2; decide)
      intro t tm lo hi
      have cases : t = a ∨ t = b ∨ t = c := by simpa [full,pre] using tm
      rcases cases with rfl | rfl | rfl
      · change 3 < min (p.1 - 1) y
        exact lt_min (by omega) part₀
      · exact (lt_irrefl _ lo).elim
      · exact ((show c.height = 2 from rfl) ▸ hi).false.elim
  obtain ⟨j₀, seen, x₀⟩ := firstVisible
  let turn : Fin w.length := ⟨(word pre).length, by omega⟩
  have wordRead : w = word pre ++ [.west] ++ extra.map (fun m => if m.2 = .north then .north else .south) := by
    simp [w, full, pre, word, a,b,c, List.append_assoc]
  have turnRead : w[turn.val]? = some .west := by
    change w[(word pre).length]? = some .west
    rw [wordRead, List.append_assoc, List.getElem?_append_right le_rfl, Nat.sub_self]
    rfl
  have turnPoint : markerPoint turn = g.castSucc := rfl
  have atZero : x (markerPoint turn) = 0 := by
    rw [turnPoint]
    simpa only [gapLeft, direction, ↓reduceIte] using gLeft
  have stationAtTurn : IsStation w (markerPoint turn) := by
    refine Or.inr (Or.inr (Or.inr ?_))
    simpa only [markerPoint, Fin.val_castSucc, Fin.val_succ, Nat.add_sub_cancel] using turnRead
  have firstPoint : x 0 = p.1-1 := by
    have st := congrArg List.head? (drawWord_stations x h)
    rw [drawn] at st
    simpa [full, pre, a,b,c, stationAbscissas, stationIndices] using st.symm
  have junctions (j : Fin w.length) (early : j.val + 1 < g.val) :
      x (markerPoint j₀) < x (markerPoint j) ∨
      (x (markerPoint j₀) = x (markerPoint j) ∧ (w.get j).switchWalls = true) := by
    rw [x₀]
    cases ray : toRay w[j.val] with
    | some label =>
      obtain ⟨r, rm, height, mark⟩ := drawWord_mark_of_order order ray
      have same := drawWord_run_eq_of_height injective rm (seg j.castSucc).runMem
        (height.trans (gapSegment_height order injective j.castSucc).symm)
      have markOnRun : (x (markerPoint j), label) ∈ (raw j.castSucc).run.marks :=
        (same.trans (read j.castSucc).2.2.2.1.symm) ▸ mark
      have coord : 3 ≤ x (markerPoint j) := by
        have before : j.castSucc.val < g.val := by
          change j.val < g.val
          omega
        rcases earlier j.castSucc before with eq | eq
        · rw [eq] at markOnRun
          exact (bounds _ (sub.subset markOnRun)).1
        · rw [eq] at markOnRun
          exact (bounds _ (List.mem_reverse.mp markOnRun)).1
      exact (lt_or_eq_of_le coord).imp id
        (fun eq => ⟨eq, (switchWalls_eq_isRay j).trans (by simp [ray])⟩)
    | none =>
      have isStation : IsStation w (markerPoint j) := by
        have index : (markerPoint j).val - 1 = j.val := by simp [markerPoint]
        rw [IsStation, index, List.getElem?_eq_getElem j.isLt]
        cases kind : w[j.val] <;> simp [kind, toRay] at ray ⊢
      have stationList := (drawWord_stations x h).symm.trans (congrArg stationAbscissas drawn)
      have atStation : x (markerPoint j) ∈ stationAbscissas full :=
        stationList ▸ List.mem_map_of_mem (mem_stationIndices_iff.mpr isStation)
      have cases : x (markerPoint j) = p.1-1 ∨ x (markerPoint j) = y ∨
          x (markerPoint j) = 0 ∨ x (markerPoint j) = finish := by
        simpa [full, pre, a,b,c, stationAbscissas] using atStation
      rcases cases with initial | east | west | final
      · have points := stations (Or.inl rfl) (firstPoint.trans initial.symm)
        exact (by have eq := congrArg Fin.val points; change 0 = j.val + 1 at eq; omega : False).elim
      · exact Or.inl (east ▸ part₀)
      · have eq := markerPoint_injective (stations stationAtTurn (atZero.trans west.symm))
        have idx : turn.val = j.val := congrArg Fin.val eq
        change (word pre).length = j.val at idx
        exact (by dsimp [g] at early; omega : False).elim
      · exact Or.inl (final ▸ part₀.trans endFar)
  have prefixOrders : CheckedComponentOrders (word pre) := by
    apply checkedComponentOrders_of_at_most_one_turn
    let labels (marks : List Mark) := marks.map (fun m => if m.2 = .north then Junction.north else .south)
    have zero (marks : List Mark) :
        (labels marks).countP (fun j => decide (j = Junction.east ∨ j = Junction.west)) = 0 := by
      induction marks with
      | nil => rfl
      | cons m ms ih =>
        change (List.cons _ (labels ms)).countP _ = 0
        rw [List.countP_cons, ih]
        cases ray : m.2 <;> simp [ray]
    have wordPre : word pre = labels a.marks ++ [.east] ++ labels b.marks := by
      simp [pre, labels, word, a,b, List.append_assoc]
    rw [runNumber, List.take_length, wordPre, List.countP_append, List.countP_append, zero, zero]
    decide
  obtain ⟨layout,encloses,addEast⟩ := ComponentAssembly.exists_layout_of_left_chain_final_run first
    order injective stations checked drawn (by simp [pre]) prefixOrders maxLast
    ((read g).2.2.2.1.symm.trans gRun) rfl direction gLeft gRight prior later nested seen junctions
  have endAt (empty : extra = []) : g = Fin.last w.length := by
    apply Fin.ext
    change (word pre).length + 1 = w.length
    simp [wordRead, empty]
  refine ⟨⟨layout,?_⟩,?_⟩
  · intro empty q ne
    rw [← endAt empty]
    have earlier : q.val < (Fin.last w.length).val :=
      lt_of_le_of_ne (Fin.le_last q) (Fin.val_injective.ne ne)
    exact encloses q ((endAt empty).symm ▸ earlier)
  · intro empty
    have zeroBefore : (0 : Gap w) < g := by change 0 < (word pre).length+1; omega
    have initialRun : (raw 0).run = a := by
      rcases earlier 0 zeroBefore with yes | no
      · exact yes
      · have side : gapLeft w (0 : Gap w) = 0 := by
          simp [gapLeft,goingRight]
        have coord : (raw 0).left = p.1-1 := by rw [(read 0).2.1,side,firstPoint]
        have leftMem := ((raw 0).run.segment_endpoints_mem (raw 0).segmentMem).1
        rw [no,coord] at leftMem
        have point : p.1-1 = y ∨ p.1-1 = 0 ∨ (p.1-1) ∈ bottom.map Prod.fst := by
          simpa [b,Run.points,List.mem_reverse,List.mem_map,or_assoc,or_comm,or_left_comm] using leftMem
        have pValid := bounds p (sub.subset List.mem_cons_self)
        rcases point with early | empty | other
        · omega
        · omega
        · obtain ⟨m,mem,eq⟩ := List.mem_map.mp other
          have mValid := bounds m mem
          omega
    have initialHeight : h (gapRun w (0 : Gap w)) = 1 :=
      (read 0).1.symm.trans (congrArg Run.height initialRun)
    let begin : Fin w.length := ⟨0,by have := turn.isLt; omega⟩
    have startAt : begin.castSucc = 0 := rfl
    have label : toRay w[begin.val] = some p.2 := by
      cases tone : p.2 <;> simp [begin,w,full,pre,word,a,toRay,tone]
    have beginRay : (w.get begin).switchWalls = true :=
      (switchWalls_eq_isRay begin).trans (by simp [label])
    obtain ⟨u,um,level,mark⟩ := drawWord_mark_of_order order label
    have higher : u.height = 1 := level.trans initialHeight
    have uEq : u = a := by
      have member : u ∈ full := drawn ▸ um
      have cases : u = a ∨ u = b ∨ u = c := by simpa [full,pre] using member
      rcases cases with eq | rfl | rfl
      · exact eq
      · cases higher
      · cases higher
    have loc : InGap x (markerPoint begin) g := by
      have sorted := List.all_eq_true.mp (ordered_of_check checked) u um
      have inside := u.mark_inside sorted mark
      have lo : 0 ≤ u.left := Nat.zero_le _
      have hi : u.right ≤ y := by
        have pValid := bounds p (sub.subset List.mem_cons_self)
        simpa [uEq,a,Run.right] using (show max (p.1-1) y ≤ y from max_le (by omega) le_rfl)
      unfold InGap
      rw [gLeft]
      exact ⟨lo.trans_lt inside.1, inside.2.trans_le hi |>.trans gRight⟩
    have startVisible : VisibleToGap x h begin g := by
      refine ⟨beginRay,loc,by rw [startAt,initialHeight,gHeight]; decide,?_⟩
      rintro ⟨k,lo,hi,_,_⟩
      rw [startAt,initialHeight] at lo
      rw [gHeight] at hi
      omega
    have maxInitial (q : Gap w) (ne : q ≠ g) : h (gapRun w q) ≤ h (gapRun w 0) := by
      have early : q < g := endAt empty ▸ lt_of_le_of_ne (Fin.le_last q) (fun eq => ne (eq.trans (endAt empty).symm))
      rw [initialHeight,← (read q).1]
      rcases earlier q early with eq | eq <;> simp [Segment.height,eq,a,b]
    have west : w.get turn = .west := Option.some.inj
      ((List.getElem?_eq_getElem turn.isLt).symm.trans turnRead)
    exact addEast (endAt empty) turn begin (Fin.ext rfl) west startAt startVisible maxInitial

/-- The positioned valley gives a flat fold when the lower two runs
share the upper run's marks and the last run extends beyond both. -/
theorem exists_layout_of_positioned_valley (first : Bool)
    (p : Mark) (rest bottom extra : List Mark) (y finish : Nat)
    (sub : (p :: rest).Sublist bottom)
    (bounds : ∀ m ∈ bottom, 3 ≤ m.1 ∧ m.1 < y ∧ m.1 % 3 = 0)
    (bottomFirst : ∃ m ∈ bottom, m.1 = 3)
    (far : ∀ m ∈ extra, y < m.1) (endFar : y < finish)
    (valid : check [⟨p.1-1,y,1,p :: rest⟩, ⟨y,0,0,bottom.reverse⟩, ⟨0,finish,2,extra⟩] = true) :
    let w := word [⟨p.1-1,y,1,p :: rest⟩, ⟨y,0,0,bottom.reverse⟩, ⟨0,finish,2,extra⟩]
    ∃ layout : TunnelWallOrder first w.get, extra = [] → ∀ q : Gap w, q ≠ Fin.last w.length →
      InsideTunnel (wallInterval layout.wallRank q) (wallInterval layout.wallRank (Fin.last w.length)) := by
  exact (exists_layout_of_positioned_valley_with_capped_east first p rest bottom extra y finish
    sub bounds bottomFirst far endFar valid).1

/-- The positioned valley folds with any ray suffix on its highest run. -/
theorem flatFoldable_of_positioned_valley (first : Bool)
    (p : Mark) (rest bottom extra : List Mark) (y finish : Nat)
    (sub : (p :: rest).Sublist bottom)
    (bounds : ∀ m ∈ bottom, 3 ≤ m.1 ∧ m.1 < y ∧ m.1 % 3 = 0)
    (bottomFirst : ∃ m ∈ bottom, m.1 = 3)
    (far : ∀ m ∈ extra, y < m.1) (endFar : y < finish)
    (valid : check [⟨p.1-1,y,1,p :: rest⟩, ⟨y,0,0,bottom.reverse⟩, ⟨0,finish,2,extra⟩] = true) :
    FlatFoldable (Assignment.fromJunctions first
      (word [⟨p.1-1,y,1,p :: rest⟩, ⟨y,0,0,bottom.reverse⟩, ⟨0,finish,2,extra⟩]).get) := by
  obtain ⟨layout, _⟩ := exists_layout_of_positioned_valley first p rest bottom extra y finish
    sub bounds bottomFirst far endFar valid
  exact (flatFoldable_iff_tunnelWallOrder _ _).mpr ⟨layout⟩

end MapFolding.GluingCandidate
