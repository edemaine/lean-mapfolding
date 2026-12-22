import MapFolding.CeilingReversal
import MapFolding.CeilingPairOrders
import MapFolding.RayPairInsertion

/-! A marked final ceiling can use the component orders of the diagram
clipped immediately before the last ray. -/

namespace MapFolding.ComponentAssembly

open GluingCandidate RayDiagram RayDiagram.Segment RayFaceAccounting
  StackAssembly TunnelInsertion

private theorem last_written_ray {long short : List Junction} {m : RayMatching.Mark}
    (read : long = short ++ [if m.2 = .north then Junction.north else .south])
    (j : Fin long.length) (last : j.val = short.length) : (long.get j).switchWalls = true := by
  have item : long[j.val]? = some (if m.2 = .north then Junction.north else .south) := by
    rw [last, read, List.getElem?_append_right le_rfl]
    simp
  have letter := Option.some.inj ((List.getElem?_eq_getElem j.isLt).symm.trans item)
  change long.get j = _ at letter
  rw [letter]
  split <;> rfl

private theorem no_lower_cut_at_final_ray {pre : List Run} {r : Run}
    {keep : List RayMatching.Mark} {m : RayMatching.Mark}
    (marks : r.marks = keep ++ [m]) :
    let word := RayDiagram.word (pre ++ [r])
    let ceiling := Fin.last word.length
    ∀ (height : RunIndex word → Nat) (columns : Finset (Gap word)),
      (∀ p ∈ columns, height (gapRun word p) < height (gapRun word ceiling)) →
      ∀ j, ¬ IncidentCut columns ceiling j := by
  dsimp only
  let word := RayDiagram.word (pre ++ [r])
  let ceiling := Fin.last word.length
  have written : ∃ short : List Junction, word = short ++ [if m.2 = .north then .north else .south] := by
    cases pre with
    | nil =>
      refine ⟨keep.map (fun k => if k.2 = .north then .north else .south), ?_⟩
      simp [word, RayDiagram.word, marks]
    | cons s rest =>
      let pre := s :: rest
      have nonempty : pre ≠ [] := by simp [pre]
      have along := word_snoc_run pre.dropLast (pre.getLast nonempty) r
      rw [List.dropLast_append_getLast nonempty] at along
      let turn := if r.height < (pre.getLast nonempty).height then Junction.east else .west
      let kept := keep.map fun k => if k.2 = .north then Junction.north else .south
      refine ⟨RayDiagram.word pre ++ [turn] ++ kept, ?_⟩
      change RayDiagram.word (pre ++ [r]) = _
      rw [along]
      simp [turn, kept, marks, List.append_assoc]
  obtain ⟨short,read⟩ := written
  intro height columns low j
  rintro (⟨atRoof, _⟩ | ⟨atRoof, member⟩)
  · have idx := congrArg Fin.val atRoof
    exact j.isLt.ne idx
  · have idx : j.val + 1 = word.length := congrArg Fin.val atRoof
    have len : short.length + 1 = word.length := by rw [read, List.length_append, List.length_singleton]
    have same : j.val = short.length := by omega
    have ray := last_written_ray (m := m) read j same
    have heights := congrArg height (ray_same_run j ray)
    rw [atRoof] at heights
    exact (low _ member).ne heights

/-- A lower child of the last gap inherits its local wall order after the
last ray is deleted. The omitted junction is incident only to gaps at
the original ceiling height. -/
theorem RayChainSections.exists_child_order_of_top_final_ray
    {pre : List Run} {r : Run} {keep : List RayMatching.Mark} {m : RayMatching.Mark} {first : Bool}
    {x : WordPoint (RayDiagram.word (pre ++ [r])) → Nat}
    {height : RunIndex (RayDiagram.word (pre ++ [r])) → Nat}
    {columns : Finset (Gap (RayDiagram.word (pre ++ [r])))} {count : Nat}
    (chain : RayChainSections first x columns count) {child : Fin (count + 1)}
    (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (drawn : drawWord x height = pre ++ [r]) (whole : check (pre ++ [r]) = true)
    (marks : r.marks = keep ++ [m])
    (maximal : (Segment.ofColumn whole (Fin.last (RayDiagram.word (pre ++ [r])).length)).IsTop)
    (p : Gap (RayDiagram.word (pre ++ [r])))
    (under : (Segment.ofColumn whole p).Within (Segment.ofColumn whole (Fin.last _)))
    (below : (Segment.ofColumn whole p).height < (Segment.ofColumn whole (Fin.last _)).height)
    (component : ∀ q, q ∈ chain.part child ↔
      ConnectedBelow ((Segment.ofColumn whole (Fin.last _)).height - 1)
        (Segment.ofColumn whole p) (Segment.ofColumn whole q))
    (smaller : ∀ w : List Junction, w.length < (RayDiagram.word (pre ++ [r])).length →
      CheckedComponentOrders w) :
    ∃ out : chain.ChildOrder height child, RayChainSections.ChildOrder.FacingPorts chain out := by
  let long := RayDiagram.word (pre ++ [r])
  let roof := Segment.ofColumn whole (Fin.last long.length)
  obtain ⟨runs,checked,embed,deleted,read,levels,overlap,_,columns,removed,_,_,children⟩ :=
    exists_scaled_top_final_ray_clip_preserving_components whole marks maximal
  let short := RayDiagram.word runs
  have length : long.length = short.length + 1 := by
    change long = short ++ [_] at read
    rw [read, List.length_append, List.length_singleton]
  obtain ⟨xs,hs,ord,inj,stations,drawing⟩ := exists_indexed_drawing_of_check checked
  have valid : check (drawWord xs hs) = true := drawing.symm ▸ checked
  have castGap (q : Gap long) : cast (congrArg Segment drawn) (gapSegment order injective q) =
      Segment.ofColumn whole q := by
    rw [CeilingCut.cast_gapSegment_eq_ofColumn order injective whole drawn q]
    congr 1
  let interval : JunctionInterval long.length short.length := ⟨0, by omega⟩
  have letters : interval.letters long.get = short.get := by
    funext j
    apply Option.some.inj
    have idx : (interval.junction j).val = j.val := Nat.zero_add _
    calc
      some (interval.letters long.get j) = long[(interval.junction j).val]? :=
        (List.getElem?_eq_getElem (interval.junction j).isLt).symm
      _ = short[j.val]? := by rw [idx, show long = short ++ [_] from read, List.getElem?_append_left j.isLt]
      _ = some (short.get j) := List.getElem?_eq_getElem j.isLt
  have project (q : Gap short) (k : Gap long) (idx : q.val = k.val) :
      embed (cast (congrArg Segment drawing) (gapSegment ord inj q)) = Segment.ofColumn whole k := by
    rw [CeilingCut.cast_gapSegment_eq_ofColumn ord inj checked drawing q]
    exact columns _ _ idx
  have projectGap (q : Gap short) :
      embed (cast (congrArg Segment drawing) (gapSegment ord inj q)) =
        cast (congrArg Segment drawn) (gapSegment order injective (interval.gap q)) := by
    rw [castGap]
    exact project q (interval.gap q) (Nat.zero_add _).symm
  have height_cast {ds es : List Run} (eq : ds = es) (s : Segment ds) :
      (cast (congrArg Segment eq) s).height = s.height := by cases eq; rfl
  have overlap_cast {ds es : List Run} (eq : ds = es) (s t : Segment ds) :
      (cast (congrArg Segment eq) s).Overlaps (cast (congrArg Segment eq) t) ↔ s.Overlaps t := by
    cases eq
    rfl
  have heightAt (q : Gap short) : height (gapRun long (interval.gap q)) = hs (gapRun short q) := by
    have same := levels (cast (congrArg Segment drawing) (gapSegment ord inj q))
    rw [projectGap, height_cast drawn, height_cast drawing] at same
    simpa only [Segment.height, gapSegment_height] using same
  have overlapAt (q k : Gap short) : GapOverlap x (interval.gap q) (interval.gap k) ↔ GapOverlap xs q k := by
    have same := overlap (cast (congrArg Segment drawing) (gapSegment ord inj q))
      (cast (congrArg Segment drawing) (gapSegment ord inj k))
    rw [projectGap, projectGap, overlap_cast drawn, overlap_cast drawing] at same
    exact same
  have low (q : Gap long) (qm : q ∈ chain.part child) : (Segment.ofColumn whole q).height < roof.height := by
    have le := ((component q).mp qm).2.1
    change (Segment.ofColumn whole q).height ≤ roof.height - 1 at le
    change (Segment.ofColumn whole p).height < roof.height at below
    omega
  have retained (q : Gap long) (qm : q ∈ chain.part child) : q.val ≤ short.length := by
    have ne : q ≠ Fin.last long.length := fun eq => (low q qm).ne (congrArg (fun k => (Segment.ofColumn whole k).height) eq)
    have different := Fin.val_injective.ne ne
    have bound := q.isLt
    change q.val < long.length + 1 at bound
    change q.val ≠ long.length at different
    omega
  have pm : p ∈ chain.part child := (component p).mpr (ConnectedBelow.refl (Nat.le_pred_of_lt below))
  let rep : Gap short := ⟨p.val, Nat.lt_succ_of_le (retained p pm)⟩
  obtain ⟨smallBlocks, top⟩ := exists_blocks first ord inj stations valid
  let index := smallBlocks.index rep
  have atTop {ds es : List Run} (eq : ds = es) (ok : check es = true) (s t : Segment ds) :
      topComponent (eq.symm ▸ ok) s = topComponent (eq.symm ▸ ok) t ↔
        topComponent ok (cast (congrArg Segment eq) s) =
          topComponent ok (cast (congrArg Segment eq) t) := by
    cases eq
    rfl
  have members (q : Gap short) : q ∈ smallBlocks.columns index ↔ interval.gap q ∈ chain.part child := by
    have a := project rep p rfl
    have b := project q (interval.gap q) (Nat.zero_add _).symm
    have same := children (cast (congrArg Segment drawing) (gapSegment ord inj rep))
      (cast (congrArg Segment drawing) (gapSegment ord inj q)) (by rwa [a, removed])
    rw [a,b,removed] at same
    rw [smallBlocks.mem_columns, top, atTop drawing checked]
    exact same.trans (component (interval.gap q)).symm
  have image : (smallBlocks.columns index).map interval.gapEmbedding = chain.part child := by
    ext q
    constructor
    · intro mem
      obtain ⟨u, um, rfl⟩ := Finset.mem_map.mp mem
      exact (members u).mp um
    · intro mem
      let u : Gap short := ⟨q.val, Nat.lt_succ_of_le (retained q mem)⟩
      have eq : interval.gap u = q := Fin.ext (Nat.zero_add _)
      exact Finset.mem_map.mpr ⟨u, (members u).mpr (eq.symm ▸ mem), eq⟩
  have atHeight (q : Gap long) : (Segment.ofColumn whole q).height = height (gapRun long q) := by
    exact (congrArg Segment.height (castGap q)).symm.trans
      ((height_cast drawn (gapSegment order injective q)).trans (gapSegment_height order injective q))
  have rayAtEnd : ∀ q ∈ chain.part child, q.val ≠ short.length := by
    intro q qm last
    let j : Fin long.length := ⟨short.length, by omega⟩
    have jRay := last_written_ray read j rfl
    have before : j.castSucc = q := Fin.ext last.symm
    have after : j.succ = Fin.last long.length := Fin.ext length.symm
    have same := congrArg height (ray_same_run j jRay)
    rw [before, after, ← atHeight q, ← atHeight (Fin.last long.length)] at same
    exact (low q qm).ne same
  have shorter : short.length < long.length := by omega
  obtain ⟨result, _, ports⟩ := smaller short shorter first xs hs ord inj stations valid smallBlocks top index
  obtain ⟨out, coordinates⟩ := chain.exists_child_order_from_prefix_with_coordinates interval rfl letters image
    (fun q k => (overlapAt q k).mp) heightAt result (by
      intro q qm last
      exact (rayAtEnd (interval.gap q) ((members q).mp qm) ((Nat.zero_add _).trans last)).elim)
  refine ⟨out, ?_⟩
  intro j k same jCross kCross jm km
  have before {j : Fin long.length} {q : Gap long} (qm : q ∈ chain.part child)
      (incident : GapIncident q j) : j.val < short.length := by
    have retained := retained q qm
    have notEnd := rayAtEnd q qm
    obtain eq | eq := incident
    · have idx : q.val = j.val := congrArg Fin.val eq
      omega
    · have idx : q.val = j.val + 1 := congrArg Fin.val eq
      omega
  have rightPort {w : List Junction} (j : Fin w.length) : GapIncident (rightTunnelColumn w j) j := by
    cases h : goingRight w j.val <;> simp [rightTunnelColumn, GapIncident, h]
  have leftPort {w : List Junction} (j : Fin w.length) : GapIncident (leftTunnelColumn w j) j := by
    cases h : goingRight w j.val <;> simp [leftTunnelColumn, GapIncident, h]
  have inPrefix (j : Fin long.length) (h : j.val < short.length) :
      ∃ t, interval.junction t = j := ⟨⟨j.val, h⟩, Fin.ext (Nat.zero_add _)⟩
  obtain ⟨j, rfl⟩ := inPrefix j (before jm (rightPort j))
  obtain ⟨k, rfl⟩ := inPrefix k (before km (leftPort k))
  have heading (j : Fin short.length) :
      goingRight long (interval.junction j).val = goingRight short j.val := by
    rw [show (interval.junction j).val = j.val from Nat.zero_add _, show long = short ++ [_] from read]
    simp only [goingRight, List.take_append_of_le_length j.isLt.le]
  have enters (j : Fin short.length) :
      interval.gap (rightTunnelColumn short j) = rightTunnelColumn long (interval.junction j) := by
    simp only [rightTunnelColumn, heading]
    split <;> simp
  have exits (j : Fin short.length) :
      interval.gap (leftTunnelColumn short j) = leftTunnelColumn long (interval.junction j) := by
    simp only [leftTunnelColumn, heading]
    split <;> simp
  rw [← enters] at jm
  rw [← exits] at km
  have jMem := (members _).mpr jm
  have kMem := (members _).mpr km
  have crosses {j : Fin short.length} {p : Gap short}
      (pm : p ∈ smallBlocks.columns index) (incident : GapIncident p j)
      (cross : ¬ RetainedCut (chain.part child) (interval.junction j)) :
      smallBlocks.index j.castSucc ≠ smallBlocks.index j.succ := by
    intro together
    have both : RetainedCut (smallBlocks.columns index) j := by
      rcases incident with rfl | rfl
      · exact ⟨pm, smallBlocks.mem_columns.mpr ((smallBlocks.mem_columns.mp pm).trans together)⟩
      · exact ⟨smallBlocks.mem_columns.mpr ((smallBlocks.mem_columns.mp pm).trans together.symm), pm⟩
    apply cross
    exact ⟨interval.gap_castSucc j ▸ (members _).mp both.1,
      interval.gap_succ j ▸ (members _).mp both.2⟩
  have parity : j.val % 2 = k.val % 2 := by
    simpa only [JunctionInterval.junction, show interval.start = 0 from rfl, Nat.zero_add] using same
  have direction : RayStationStack.leftBelow first long (interval.junction k) =
      RayStationStack.leftBelow first short k := by
    have letter := congrFun letters k
    change long.get (interval.junction k) = short.get k at letter
    unfold RayStationStack.leftBelow
    rw [letter, show (interval.junction k).val = k.val from Nat.zero_add _]
  change if RayStationStack.leftBelow first long (interval.junction k) then
      BelowTunnel (coordinateInterval out.order.coord (rightTunnelColumn long (interval.junction j)))
        (coordinateInterval out.order.coord (leftTunnelColumn long (interval.junction k)))
    else BelowTunnel (coordinateInterval out.order.coord (leftTunnelColumn long (interval.junction k)))
      (coordinateInterval out.order.coord (rightTunnelColumn long (interval.junction j)))
  rw [direction, ← enters, ← exits, coordinates _ jMem, coordinates _ kMem]
  exact ports parity (crosses jMem (rightPort j) jCross) (crosses kMem (leftPort k) kCross)
    (smallBlocks.mem_columns.mp jMem).symm (smallBlocks.mem_columns.mp kMem).symm

theorem RayChainPartition.exists_child_order_of_top_final_ray
    {pre : List Run} {r : Run} {keep : List RayMatching.Mark} {m : RayMatching.Mark} {first : Bool}
    {x : WordPoint (RayDiagram.word (pre ++ [r])) → Nat}
    {height : RunIndex (RayDiagram.word (pre ++ [r])) → Nat}
    {columns : Finset (Gap (RayDiagram.word (pre ++ [r])))} {count : Nat}
    (chain : RayChainPartition first x columns count) {child : Fin (count + 1)}
    (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (drawn : drawWord x height = pre ++ [r]) (whole : check (pre ++ [r]) = true)
    (marks : r.marks = keep ++ [m])
    (maximal : (Segment.ofColumn whole (Fin.last (RayDiagram.word (pre ++ [r])).length)).IsTop)
    (p : Gap (RayDiagram.word (pre ++ [r])))
    (under : (Segment.ofColumn whole p).Within (Segment.ofColumn whole (Fin.last _)))
    (below : (Segment.ofColumn whole p).height < (Segment.ofColumn whole (Fin.last _)).height)
    (component : ∀ q, q ∈ chain.part child ↔
      ConnectedBelow ((Segment.ofColumn whole (Fin.last _)).height - 1)
        (Segment.ofColumn whole p) (Segment.ofColumn whole q))
    (smaller : ∀ w : List Junction, w.length < (RayDiagram.word (pre ++ [r])).length →
      CheckedComponentOrders w) :
    Nonempty (chain.ChildOrder height child) := by
  obtain ⟨out, _⟩ := chain.sections.exists_child_order_of_top_final_ray order injective drawn
    whole marks maximal p under below component smaller
  exact ⟨⟨out.order,out.contains,out.exposed⟩⟩

/-- Children of a covered terminal gap obtain orders from the clipped
prefix. None of their ports use the last ray. -/
theorem _root_.MapFolding.RayFaceAccounting.CoveredCeilingChain.exists_child_orders_of_top_final_ray
    {pre : List Run} {r : Run} {keep : List RayMatching.Mark} {m : RayMatching.Mark} {first : Bool}
    {x : WordPoint (RayDiagram.word (pre ++ [r])) → Nat}
    {height : RunIndex (RayDiagram.word (pre ++ [r])) → Nat}
    {n : Nat} {order : WordDrawingOrder x height} {injective : Function.Injective height}
    (chain : CoveredCeilingChain order injective (Fin.last _) n)
    (stations : ∀ {s t}, IsStation (RayDiagram.word (pre ++ [r])) s → x s = x t → s = t)
    (checked : check (drawWord x height) = true)
    (drawn : drawWord x height = pre ++ [r]) (whole : check (pre ++ [r]) = true)
    (marks : r.marks = keep ++ [m])
    (maximal : (Segment.ofColumn whole (Fin.last (RayDiagram.word (pre ++ [r])).length)).IsTop)
    (opposite : ∀ j k : Fin n, j.val + 1 = k.val → (chain.ray j).val.val % 2 ≠ (chain.ray k).val.val % 2)
    (smaller : ∀ w : List Junction, w.length < (RayDiagram.word (pre ++ [r])).length →
      CheckedComponentOrders w) :
    Nonempty (∀ k, (chain.partition first stations checked opposite).ChildOrder height k) := by
  suffices all : ∀ k : Fin (n + 1),
      Nonempty ((chain.partition first stations checked opposite).ChildOrder height k) from
    ⟨fun k => Classical.choice (all k)⟩
  intro k
  let lower := (chain.component k).val
  let partition := chain.partition first stations checked opposite
  have own (q : Gap (RayDiagram.word (pre ++ [r]))) : q ∈ partition.part k ↔ chain.Owns k q :=
    chain.mem_partition_part stations checked opposite
  have under : lower.val.ofBelowHeight.Within (gapSegment order injective (Fin.last _)) := by
    obtain ⟨p, atP⟩ := (gapSegment_bijective order injective).2 lower.val.ofBelowHeight
    have pm : p ∈ chain.lowerColumns := chain.mem_lowerColumns.mpr ⟨k, by
      change (gapSegment order injective p).Within lower.val.ofBelowHeight
      rw [atP]
      exact Within.refl _⟩
    exact atP ▸ ((chain.mem_lowerColumns_iff_within checked).mp pm).2
  obtain ⟨p, toward, low, component⟩ := partition.lower_component_columns k
    drawn whole lower under own
  exact partition.exists_child_order_of_top_final_ray order injective drawn whole marks maximal
    p toward low component smaller

/-- The clipped prefix orders the facing ports of each lower component. -/
theorem _root_.MapFolding.RayFaceAccounting.CoveredCeilingChain.exists_facing_child_orders_of_top_final_ray
    {pre : List Run} {r : Run} {keep : List RayMatching.Mark} {m : RayMatching.Mark} {first : Bool}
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
      CheckedComponentOrders w) :
    ∃ children : ∀ k, (chain.sections first stations checked).ChildOrder height k,
      ∀ k, RayChainSections.ChildOrder.FacingPorts (chain.sections first stations checked) (children k) := by
  let sections := chain.sections first stations checked
  suffices all : ∀ k : Fin (n + 1), ∃ child : sections.ChildOrder height k,
      RayChainSections.ChildOrder.FacingPorts sections child by
    choose children facing using all
    exact ⟨children, facing⟩
  intro k
  let lower := (chain.component k).val
  have own (q : Gap (RayDiagram.word (pre ++ [r]))) : q ∈ sections.part k ↔ chain.Owns k q :=
    chain.mem_sections_part stations checked
  have under : lower.val.ofBelowHeight.Within (gapSegment order injective (Fin.last _)) := by
    obtain ⟨p, atP⟩ := (gapSegment_bijective order injective).2 lower.val.ofBelowHeight
    have pm : p ∈ chain.lowerColumns := chain.mem_lowerColumns.mpr ⟨k, by
      change (gapSegment order injective p).Within lower.val.ofBelowHeight
      rw [atP]
      exact Within.refl _⟩
    exact atP ▸ ((chain.mem_lowerColumns_iff_within checked).mp pm).2
  obtain ⟨p, toward, low, component⟩ := sections.lower_component_columns k
    drawn whole lower under own
  exact sections.exists_child_order_of_top_final_ray order injective drawn whole marks maximal
    p toward low component smaller

/-- Children on the nonempty side of a terminal cut obtain their orders
from the drawing clipped before the last ray. -/
theorem CeilingSideChain.exists_child_orders_of_top_final_ray
    {pre : List Run} {r : Run} {keep : List RayMatching.Mark} {m : RayMatching.Mark} {first b : Bool}
    {x : WordPoint (RayDiagram.word (pre ++ [r])) → Nat}
    {height : RunIndex (RayDiagram.word (pre ++ [r])) → Nat}
    {n : Nat} {order : WordDrawingOrder x height} {injective : Function.Injective height}
    {cut : CeilingCut x (Fin.last _)} (chain : CeilingSideChain order injective cut b n)
    (stations : ∀ {s t}, IsStation (RayDiagram.word (pre ++ [r])) s → x s = x t → s = t)
    (checked : check (drawWord x height) = true)
    (drawn : drawWord x height = pre ++ [r]) (whole : check (pre ++ [r]) = true)
    (marks : r.marks = keep ++ [m])
    (maximal : (Segment.ofColumn whole (Fin.last (RayDiagram.word (pre ++ [r])).length)).IsTop)
    (phase : Nat) (alternates : ∀ k : Fin n, (chain.ray k).val.val % 2 = (phase + k.val) % 2)
    (smaller : ∀ w : List Junction, w.length < (RayDiagram.word (pre ++ [r])).length →
      CheckedComponentOrders w) :
    Nonempty (∀ k, (chain.partition first phase stations checked alternates).ChildOrder height k) := by
  suffices all : ∀ k : Fin (n + 1),
      Nonempty ((chain.partition first phase stations checked alternates).ChildOrder height k) from
    ⟨fun k => Classical.choice (all k)⟩
  intro k
  let lower := (chain.component k).lower
  let partition := chain.partition first phase stations checked alternates
  have own (q : Gap (RayDiagram.word (pre ++ [r]))) : q ∈ partition.part k ↔ chain.Owns k q :=
    chain.mem_partition_part first phase stations checked alternates
  have under : lower.val.ofBelowHeight.Within (gapSegment order injective (Fin.last _)) := by
    obtain ⟨p, atP⟩ := (gapSegment_bijective order injective).2 lower.val.ofBelowHeight
    have pm : p ∈ chain.columns := chain.mem_columns.mpr ⟨k, by
      change (gapSegment order injective p).Within lower.val.ofBelowHeight
      rw [atP]
      exact Within.refl _⟩
    exact atP ▸ ((chain.mem_columns_iff_within_side checked).mp pm).2.1
  obtain ⟨p, toward, low, component⟩ := partition.lower_component_columns k
    drawn whole lower under own
  exact partition.exists_child_order_of_top_final_ray order injective drawn whole marks maximal
    p toward low component smaller

private theorem final_gap_isTop {word : List Junction} {x : WordPoint word → Nat}
    {height : RunIndex word → Nat} {first : Bool} (blocks : Blocks first x) {i : Fin (blocks.boundaries + 1)}
    {order : WordDrawingOrder x height} {injective : Function.Injective height}
    (checked : check (drawWord x height) = true)
    (top : ∀ a b : Gap word, blocks.index a = blocks.index b ↔
      topComponent checked (gapSegment order injective a) = topComponent checked (gapSegment order injective b))
    {runs : List Run} (drawn : drawWord x height = runs)
    (read : RayDiagram.word runs = word)
    (gm : Fin.last word.length ∈ blocks.columns i)
    (highest : ∀ p ∈ blocks.columns i, p ≠ Fin.last word.length →
      height (gapRun word p) < height (gapRun word (Fin.last word.length))) :
    (Segment.ofColumn (drawn ▸ checked) (Fin.last (RayDiagram.word runs).length)).IsTop := by
  subst word
  let ceiling := Fin.last (RayDiagram.word runs).length
  have root := blocks.highest_gap_eq_top_root checked top gm (fun {_} => highest _)
  have isTop : (gapSegment order injective ceiling).IsTop :=
    root.symm ▸ (topComponent checked (gapSegment order injective ceiling)).property
  have carry {rs ts : List Run} (eq : rs = ts) (s : Segment rs) :
      s.IsTop → (cast (congrArg Segment eq) s).IsTop := by cases eq; exact id
  have eq : cast (congrArg Segment drawn) (gapSegment order injective ceiling) =
      Segment.ofColumn (drawn ▸ checked) ceiling := by
    rw [CeilingCut.cast_gapSegment_eq_ofColumn order injective (drawn ▸ checked) drawn ceiling]
    congr 1
  exact eq ▸ carry drawn _ isTop

/-- An uncovered terminal gap whose cut permits assembly from the lower
children. The children themselves are ordered by the shorter word. -/
structure Blocks.UncoveredTerminalRayCeiling {word : List Junction} {x : WordPoint word → Nat}
    {first : Bool} (blocks : Blocks first x) {height : RunIndex word → Nat}
    (i : Fin (blocks.boundaries + 1)) (order : WordDrawingOrder x height)
    (injective : Function.Injective height) where
  prefixRuns : List Run
  last : Run
  retained : List RayMatching.Mark
  mark : RayMatching.Mark
  drawing : drawWord x height = prefixRuns ++ [last]
  marks : last.marks = retained ++ [mark]
  cut : CeilingCut x (Fin.last word.length)
  member : Fin.last word.length ∈ blocks.columns i
  highest : ∀ p ∈ blocks.columns i, p ≠ Fin.last word.length →
    height (gapRun word p) < height (gapRun word (Fin.last word.length))
  contacts : Nat
  phase : Nat
  chain : CeilingSideChain order injective cut (goingRight word word.length) contacts
  alternates : ∀ k : Fin contacts, (chain.ray k).val.val % 2 = (phase + k.val) % 2
  ends : cut.EndPorts chain blocks i phase
  opposite : ∀ {j k : Fin word.length},
    blocks.index j.castSucc ≠ blocks.index j.succ → blocks.index k.castSucc ≠ blocks.index k.succ →
    blocks.index (rightTunnelColumn word j) = i → blocks.index (leftTunnelColumn word k) = i →
    j.val % 2 ≠ k.val % 2

/-- An uncovered terminal gap can be reassembled from the components
of the diagram clipped before its last ray. -/
theorem Blocks.hasCheckedComponentOrder_of_uncovered_terminal_ray
    {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
    {first : Bool} (blocks : Blocks first x) {i : Fin (blocks.boundaries + 1)}
    {order : WordDrawingOrder x height} {injective : Function.Injective height}
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true)
    (top : ∀ a b : Gap word, blocks.index a = blocks.index b ↔
      topComponent checked (gapSegment order injective a) = topComponent checked (gapSegment order injective b))
    (shape : blocks.UncoveredTerminalRayCeiling i order injective)
    (smaller : ∀ short : List Junction, short.length < word.length → CheckedComponentOrders short) :
    blocks.HasCheckedComponentOrder order injective i := by
  obtain ⟨pre,r,keep,m,drawn,marks,cut,gm,highest,n,phase,chain,alternates,ends,opposite⟩ := shape
  have read := (word_drawWord_of_order order).symm.trans (congrArg RayDiagram.word drawn)
  subst word
  let long := RayDiagram.word (pre ++ [r])
  let ceiling := Fin.last long.length
  have whole : check (pre ++ [r]) = true := drawn ▸ checked
  have maximal := final_gap_isTop blocks checked top drawn rfl gm highest
  obtain ⟨children⟩ := chain.exists_child_orders_of_top_final_ray stations checked drawn whole
    marks maximal phase alternates smaller
  have side (b : Bool) :
      Nonempty (CeilingCut.SideWallOrder blocks ceiling height (cut.sideColumns blocks i b)) := by
    by_cases present : b = goingRight long ceiling.val
    · subst b
      exact cut.exists_side_wall_order_of_chain checked stations top gm highest
        phase chain alternates children ends
    · apply Nonempty.intro ∘ CeilingCut.SideWallOrder.of_empty
      apply Finset.not_nonempty_iff_eq_empty.mp
      rintro ⟨p, mem⟩
      have location := cut.side_columns_before_after order mem
      have differing : (b == goingRight long ceiling.val) ≠ true := fun h => present (beq_iff_eq.mp h)
      change (if (b == goingRight long ceiling.val) = true then p.val < ceiling.val else ceiling.val < p.val) at location
      have after : ceiling.val < p.val := by simpa only [differing, Bool.false_eq_true, ite_false] using location
      exact (Nat.not_lt_of_ge (Nat.le_of_lt_succ p.isLt)) after
  have compatible : cut.PortsCompatible blocks i height := by
    intro j k p incident _ _ _ _ _
    have noCut := no_lower_cut_at_final_ray (pre := pre) marks height
      (cut.sideColumns blocks i true ∪ cut.sideColumns blocks i false) (by
        intro q qm
        have member {b : Bool} (h : q ∈ cut.sideColumns blocks i b) :
            q ∈ blocks.columns i ∧ q ≠ ceiling := by
          obtain ⟨own, different, _⟩ := cut.mem_sideColumns.mp h
          exact ⟨own, different⟩
        obtain ⟨own, different⟩ := (Finset.mem_union.mp qm).elim member member
        exact highest q own different) j
    exact (noCut incident).elim
  let sides (b : Bool) := Classical.choice (side b)
  obtain ⟨result, _, enclosed⟩ := cut.exists_local_wall_order_preserving_sides order gm highest
    (fun b => (sides b).order) (fun b => (sides b).nested) (fun b => (sides b).free) compatible
  exact blocks.hasCheckedComponentOrder_of_outermost top gm (fun {_} => highest _) result enclosed opposite

/-- At every maximal component of a checked word, the two span
endpoints have opposite parities. -/
def CheckedSpanSides (word : List Junction) : Prop :=
  ∀ (x : WordPoint word → Nat) (height : RunIndex word → Nat)
    (order : WordDrawingOrder x height) (injective : Function.Injective height),
    check (drawWord x height) = true →
    ∀ g : Gap word, (gapSegment order injective g).IsTop → (gapSegment order injective g).SpanSidesOpposite

/-- For a single run, each overlap component is one gap. -/
theorem checkedSpanSides_of_no_turn {word : List Junction}
    (none : runNumber word word.length = 0) : CheckedSpanSides word := by
  intro x height order injective checked g _
  have stations : ∀ {s t}, IsStation word s → x s = x t → s = t :=
    drawWord_stations_separate_of_check order checked
  let seg := gapSegment order injective
  have sole (s : Segment (drawWord x height)) (under : s.Within (seg g)) : s = seg g := by
    obtain ⟨q,rfl⟩ := (gapSegment_bijective order injective).2 s
    have same : gapRun word q = gapRun word g := by
      have a := (gapRun word q).isLt
      have b := (gapRun word g).isLt
      change (gapRun word q).val < runNumber word word.length + 1 at a
      change (gapRun word g).val < runNumber word word.length + 1 at b
      exact Fin.ext (by omega)
    apply under.eq_of_height_eq checked
    simp only [seg, Segment.height, gapSegment_height, same]
  have left : (seg g).spanLeft = x (gapLeft word g) := by
    obtain ⟨s,inside,atS⟩ := (seg g).spanLeft_attained
    rw [sole s inside] at atS
    exact atS.symm
  have right : (seg g).spanRight = x (gapRight word g) := by
    obtain ⟨s,inside,atS⟩ := (seg g).spanRight_attained
    rw [sole s inside] at atS
    exact atS.symm
  exact Segment.spanSidesOpposite_of_endpoint_span stations checked left right

/-- Every proper descendant meets the ceiling through its maximal
component below that ceiling. -/
theorem _root_.MapFolding.RayDiagram.Segment.exists_lower_component_of_within
    {runs : List Run} {roof s : Segment runs} (checked : check runs = true)
    (under : s.Within roof) (different : s ≠ roof) :
    ∃ A : LowerComponent roof, s.Within A.val.ofBelowHeight ∧ MeetsCeiling roof A := by
  have low := lt_of_le_of_ne under.height_le (fun e => different (under.eq_of_height_eq checked e))
  let a := s.toBelowHeight low
  obtain ⟨A,member⟩ := exists_top_belowHeight checked a
  have aInside : a.ofBelowHeight.Within roof := by simpa only [a,ofBelowHeight_toBelowHeight] using under
  obtain ⟨b,h,overlap⟩ := (connects_to_highest_iff_contact checked).mp aInside
  have ht : A.val.height < roof.height := (mem_belowHeight.mp A.val.runMem).2
  have path := (member.symm.mono (Nat.le_pred_of_lt ht)).trans h
  have hit := (contact_iff_span_overlap checked A.val).mp
    ⟨b,A.property.contains_connected path,overlap⟩
  exact ⟨A,by simpa only [a,ofBelowHeight_toBelowHeight] using within_ofBelowHeight_iff.mpr member,hit⟩

/-- A lower component reaching an endpoint of its ceiling supplies the
outer span endpoint on that side. -/
theorem _root_.MapFolding.RayDiagram.Segment.span_edges_of_reaching_child
    {runs : List Run} {roof : Segment runs} (valid : check runs = true)
    (lower : RayFaceAccounting.LowerComponent roof) (inside : lower.val.ofBelowHeight.Within roof) :
    (lower.val.spanLeft ≤ roof.left ∧ roof.left < lower.val.spanRight →
      roof.spanLeft = lower.val.spanLeft) ∧
    (lower.val.spanLeft < roof.right ∧ roof.right ≤ lower.val.spanRight →
      roof.spanRight = lower.val.spanRight) := by
  have nested := inside.span_nested
  rw [(spans_ofBelowHeight lower.val).1,(spans_ofBelowHeight lower.val).2] at nested
  constructor
  · intro reach
    apply le_antisymm nested.1
    obtain ⟨s,hs,edge⟩ := roof.spanLeft_attained
    rw [← edge]
    by_cases same : s = roof
    · exact same.symm ▸ reach.1
    obtain ⟨A,belongs,hit⟩ := Segment.exists_lower_component_of_within valid hs same
    have b := span_bounds belongs
    rw [(spans_ofBelowHeight A.val).1] at b
    by_cases eq : A = lower
    · exact eq ▸ b.1
    · have separated := below_top_spans_separated valid eq
      exact separated.elim (fun h => (hit.2.not_ge (h.trans reach.1)).elim)
        (fun h => reach.1.trans (reach.2.le.trans (h.trans b.1)))
  · intro reach
    apply le_antisymm _ nested.2
    obtain ⟨s,hs,edge⟩ := roof.spanRight_attained
    rw [← edge]
    by_cases same : s = roof
    · exact same.symm ▸ reach.2
    obtain ⟨A,belongs,hit⟩ := Segment.exists_lower_component_of_within valid hs same
    have b := span_bounds belongs
    rw [(spans_ofBelowHeight A.val).2] at b
    by_cases eq : A = lower
    · exact eq ▸ b.2
    · have separated := below_top_spans_separated valid eq
      exact separated.elim (fun h => b.2.trans (h.trans (reach.1.le.trans reach.2)))
        (fun h => (hit.1.not_ge (reach.2.trans h)).elim)

/-- Only the final gap lies on the word-end side of its empty cut. -/
theorem CeilingCut.span_edge_at_final_endpoint
    {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
    (cut : CeilingCut x (Fin.last word.length))
    (order : WordDrawingOrder x height) (injective : Function.Injective height) :
    let g := Fin.last word.length
    let roof := gapSegment order injective g
    if goingRight word g.val then roof.spanRight = x g.succ else roof.spanLeft = x g.succ := by
  dsimp only
  let g := Fin.last word.length
  let roof := gapSegment order injective g
  have before (p : Gap word) (pNe : p ≠ g) : p.val + 1 ≤ word.length := by
    have diff := Fin.val_injective.ne pNe
    change p.val ≠ word.length at diff
    have bound := p.isLt
    omega
  change (if goingRight word word.length then roof.spanRight = x g.succ else roof.spanLeft = x g.succ)
  cases travel : goingRight word word.length
  · have geom : gapLeft word g = g.succ := by simp [g,gapLeft,travel]
    change roof.spanLeft = x g.succ
    rw [← geom]
    apply le_antisymm (span_bounds (Within.refl roof)).1
    obtain ⟨s,_,edge⟩ := roof.spanLeft_attained
    obtain ⟨p,rfl⟩ := (gapSegment_bijective order injective).2 s
    rw [← edge]
    by_cases pg : p = g
    · exact pg.symm ▸ le_rfl
    have starts := cut.word_point_le_iff order (gapLeft word p)
    change x (gapLeft word p) ≤ cut.left ↔
      (if goingRight word word.length then (gapLeft word p).val ≤ word.length
        else word.length < (gapLeft word p).val) at starts
    rw [travel] at starts
    have pval : (gapLeft word p).val ≤ word.length := by
      have b := before p pg
      cases h : goingRight word p.val <;> simp [gapLeft,h] <;> omega
    exact cut.inside.1.trans (lt_of_not_ge (fun le => (Nat.not_lt.mpr pval) (starts.mp le))).le
  · have geom : gapRight word g = g.succ := by simp [g,gapRight,travel]
    change roof.spanRight = x g.succ
    rw [← geom]
    refine le_antisymm ?_ (span_bounds (Within.refl roof)).2
    obtain ⟨s,_,edge⟩ := roof.spanRight_attained
    obtain ⟨p,rfl⟩ := (gapSegment_bijective order injective).2 s
    rw [← edge]
    by_cases pg : p = g
    · exact pg.symm ▸ le_rfl
    have finish := cut.word_point_le_iff order (gapRight word p)
    change x (gapRight word p) ≤ cut.left ↔
      (if goingRight word word.length then (gapRight word p).val ≤ word.length
        else word.length < (gapRight word p).val) at finish
    rw [travel] at finish
    have pval : (gapRight word p).val ≤ word.length := by
      have b := before p pg
      cases h : goingRight word p.val <;> simp [gapRight,h] <;> omega
    exact ((finish.mpr pval).trans_lt cut.inside.2).le

/-- On the endpoint side of an uncovered final gap, the ceiling cut
leaves no other gap. The final ray bounds the other side of the span. -/
theorem CeilingCut.span_edges_of_final_ray
    {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
    (cut : CeilingCut x (Fin.last word.length))
    (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (checked : check (drawWord x height) = true)
    {j : Fin word.length} (last : j.succ = Fin.last word.length)
    (ray : (word.get j).switchWalls = true) :
    (gapSegment order injective (Fin.last word.length)).spanLeft =
        x (gapLeft word (Fin.last word.length)) ∧
      (gapSegment order injective (Fin.last word.length)).spanRight =
        x (gapRight word (Fin.last word.length)) := by
  let g := Fin.last word.length
  let roof := gapSegment order injective g
  have atRay : g.castSucc = markerPoint j := Fin.ext (congrArg Fin.val last).symm
  have level : height (gapRun word g) ≤ height (gapRun word j.castSucc) := by
    rw [show g = j.succ from last.symm, ← ray_same_run j ray]
  have rayEnds := Segment.span_edges_of_endpoint_ray (g := g) (order := order) (injective := injective) checked ray level
  have endpoint := cut.span_edge_at_final_endpoint order injective
  change (if goingRight word g.val then roof.spanRight = x g.succ else roof.spanLeft = x g.succ) at endpoint
  cases travel : goingRight word g.val
  · refine ⟨?_,rayEnds.2 (congrArg x (by simp [gapRight,travel,atRay]))⟩
    change roof.spanLeft = x (gapLeft word g)
    simpa only [gapLeft,travel,Bool.false_eq_true,ite_false] using
      (show roof.spanLeft = x g.succ by simpa only [travel,Bool.false_eq_true,ite_false] using endpoint)
  · refine ⟨rayEnds.1 (congrArg x (by simp [gapLeft,travel,atRay])),?_⟩
    change roof.spanRight = x (gapRight word g)
    simpa only [gapRight,travel,ite_true] using
      (show roof.spanRight = x g.succ by simpa only [travel,ite_true] using endpoint)

/-- The terminal ray and an empty ceiling cut fix the parity of the final span. -/
theorem CeilingCut.spanSidesOpposite_of_final_ray
    {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
    (cut : CeilingCut x (Fin.last word.length))
    (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true)
    {j : Fin word.length} (last : j.succ = Fin.last word.length)
    (ray : (word.get j).switchWalls = true) :
    (gapSegment order injective (Fin.last word.length)).SpanSidesOpposite := by
  obtain ⟨left,right⟩ := cut.span_edges_of_final_ray order injective checked last ray
  exact Segment.spanSidesOpposite_of_endpoint_span stations checked left right

/-- An uncovered initial gap with an outgoing ray has the parity
of its own two endpoints. Its ceiling cut leaves no gap on the left. -/
theorem CeilingCut.spanSidesOpposite_of_initial_ray
    {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
    (cut : CeilingCut x (0 : Gap word))
    (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true)
    {j : Fin word.length} (initial : j.castSucc = (0 : Gap word))
    (ray : (word.get j).switchWalls = true) :
    (gapSegment order injective (0 : Gap word)).SpanSidesOpposite := by
  let g : Gap word := 0
  let roof := gapSegment order injective g
  have index : g.val = 0 := rfl
  have atRay : g.succ = markerPoint j := by
    have first : j.val = 0 := congrArg Fin.val initial
    exact Fin.ext (by change g.val + 1 = j.val + 1; rw [index,first])
  have direction : goingRight word g.val = true := rfl
  have level : height (gapRun word g) ≤ height (gapRun word j.castSucc) := by
    rw [initial]
  have right := (Segment.span_edges_of_endpoint_ray (g := g) (order := order)
    (injective := injective) checked ray level).2 (congrArg x (by simp [gapRight,direction,atRay]))
  apply Segment.spanSidesOpposite_of_endpoint_span stations checked _ right
  apply le_antisymm (span_bounds (Within.refl roof)).1
  obtain ⟨s,under,edge⟩ := roof.spanLeft_attained
  obtain ⟨p,rfl⟩ := (gapSegment_bijective order injective).2 s
  rw [← edge]
  by_cases pg : p = g
  · exact pg.symm ▸ le_rfl
  have starts := cut.word_point_le_iff order (gapLeft word p)
  change x (gapLeft word p) ≤ cut.left ↔
    (if goingRight word g.val then (gapLeft word p).val ≤ g.val else g.val < (gapLeft word p).val) at starts
  rw [direction] at starts
  have pVal : g.val < (gapLeft word p).val := by
    have neq := Fin.val_injective.ne pg
    cases travel : goingRight word p.val <;> simp [gapLeft,travel,index] at neq ⊢
    all_goals omega
  exact cut.inside.1.trans (lt_of_not_ge (fun h => pVal.not_ge (starts.mp h))).le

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

private theorem height_eq_of_endpoint_marker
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

/-- A gap exposed on the upper boundary of a component has the same
right-end parity as that component's span. Exposure is tested at a
point of the gap, including either of its endpoints. -/
def _root_.MapFolding.RayDiagram.Segment.VisibleGapsHaveSpanPhase
    {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
    (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (root : Segment (drawWord x height)) : Prop :=
  ∀ (p : Gap word), (gapSegment order injective p).Within root →
    ∀ a : Nat, x (gapLeft word p) ≤ a → a ≤ x (gapRight word p) →
      (∀ q : Gap word, (gapSegment order injective q).Within root →
        x (gapLeft word q) ≤ a → a ≤ x (gapRight word q) →
          height (gapRun word q) ≤ height (gapRun word p)) →
      ∀ s : WordPoint word, x s = root.spanRight → (s.val + 1) % 2 = rightEndParity word p

/-- A turn below a ceiling exposes its lower incident gap from above
in the child it attaches to. A taller gap through the turn would
block the connector, and no other gap can end at the turn station. -/
private theorem visible_lower_port_of_turn
    {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
    {order : WordDrawingOrder x height} {injective : Function.Injective height}
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true)
    {j : Fin word.length} (turn : (word.get j).switchWalls = false)
    {p g : Gap word}
    (across : (p = j.castSucc ∧ g = j.succ) ∨ (p = j.succ ∧ g = j.castSucc))
    {root : Segment (drawWord x height)}
    (below : root.height < height (gapRun word g))
    (q : Gap word) (owned : (gapSegment order injective q).Within root)
    (left : x (gapLeft word q) ≤ x (markerPoint j))
    (right : x (markerPoint j) ≤ x (gapRight word q)) :
    height (gapRun word q) ≤ height (gapRun word p) := by
  have low : height (gapRun word q) < height (gapRun word g) := by
    have level := owned.height_le.trans_lt below
    simpa only [Segment.height, gapSegment_height] using level
  have station : IsStation word (markerPoint j) := by
    change word[j.val].switchWalls = false at turn
    cases read : word[j.val] <;> simp [Junction.switchWalls, read] at turn <;> simp [IsStation, markerPoint, read]
  by_cases endpoint : x (gapLeft word q) = x (markerPoint j) ∨ x (gapRight word q) = x (markerPoint j)
  · have ends : markerPoint j = gapLeft word q ∨ markerPoint j = gapRight word q :=
      endpoint.imp (fun eq => stations station eq.symm) (fun eq => stations station eq.symm)
    have step : markerPoint j = q.castSucc ∨ markerPoint j = q.succ := by
      cases travel : goingRight word q.val <;> simpa [gapLeft, gapRight, travel, or_comm] using ends
    have incident : GapIncident q j := by
      rcases step with prev | next
      · have index : q.val = j.val + 1 := congrArg Fin.val prev.symm
        exact Or.inr (Fin.ext index)
      · exact Or.inl (Fin.ext (Nat.succ.inj (congrArg Fin.val next.symm)))
    have same : q = p ∨ q = g := by
      rcases across with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact incident
      · exact incident.symm
    rcases same with rfl | rfl
    · exact le_rfl
    · exact (lt_irrefl _ low).elim
  · have inside : InGap x (markerPoint j) q := by
      exact ⟨lt_of_le_of_ne left (fun eq => endpoint (Or.inl eq)),
        lt_of_le_of_ne right (fun eq => endpoint (Or.inr eq.symm))⟩
    have simple := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp checked).1).1
    have clear := (RayDiagram.simpleCenterline_drawWord_iff_of_order order injective stations).mp simple
    rcases RayDiagram.height_outside_turn_of_through order injective stations clear turn inside with high | low'
    · exact (low.not_gt (across.elim (fun h => h.2.symm ▸ high.2) (fun h => h.2.symm ▸ high.1))).elim
    · exact across.elim (fun h => h.1.symm ▸ low'.1.le) (fun h => h.1.symm ▸ low'.2.le)

/-- The visible lower port transfers the folded side of a turn to the
right end of its attaching child's span. -/
theorem Segment.span_phase_at_turn
    {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
    {order : WordDrawingOrder x height} {injective : Function.Injective height}
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true)
    {j : Fin word.length} (turn : (word.get j).switchWalls = false)
    {p g : Gap word}
    (across : (p = j.castSucc ∧ g = j.succ) ∨ (p = j.succ ∧ g = j.castSucc))
    {root : Segment (drawWord x height)}
    (below : root.height < height (gapRun word g))
    (owned : (gapSegment order injective p).Within root)
    (phase : root.VisibleGapsHaveSpanPhase order injective)
    {s : WordPoint word} (atRight : x s = root.spanRight) :
    (s.val + 1) % 2 = rightEndParity word g := by
  have incident : GapIncident p j := across.imp And.left And.left
  have atTurn := incident_end incident
  have width := order.gaps p
  have left : x (gapLeft word p) ≤ x (markerPoint j) := by
    rcases atTurn with eq | eq
    · rw [eq]
    · exact width.le.trans_eq (congrArg x eq)
  have right : x (markerPoint j) ≤ x (gapRight word p) := by
    rcases atTurn with eq | eq
    · exact (congrArg x eq).symm.trans_le width.le
    · rw [eq]
  have sameEnd : rightEndParity word p = rightEndParity word g := by
    rcases across with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact rightEndParity_eq_of_turn turn
    · exact (rightEndParity_eq_of_turn turn).symm
  exact (phase p owned (x (markerPoint j)) left right
    (visible_lower_port_of_turn stations checked turn across below) s atRight).trans sameEnd

private theorem span_right_word_point
    {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
    (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (root : Segment (drawWord x height)) :
    ∃ s : WordPoint word, x s = root.spanRight := by
  obtain ⟨edge, _, atRight⟩ := root.spanRight_attained
  obtain ⟨q, rfl⟩ := (gapSegment_bijective order injective).2 edge
  exact ⟨gapRight word q, atRight⟩

/-- For a component with only retained turns, every gap has the
right-end parity of the component's span. -/
theorem Blocks.visibleGapsHaveSpanPhase_of_internal_turns
    {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat} {first : Bool}
    {blocks : Blocks first x} {i : Fin (blocks.boundaries + 1)}
    {order : WordDrawingOrder x height} {injective : Function.Injective height}
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true)
    (top : ∀ a b : Gap word, blocks.index a = blocks.index b ↔
      topComponent checked (gapSegment order injective a) = topComponent checked (gapSegment order injective b))
    {g : Gap word} (gm : g ∈ blocks.columns i) (maximal : (gapSegment order injective g).IsTop)
    (turns : blocks.InternalTurns i) :
    (gapSegment order injective g).VisibleGapsHaveSpanPhase order injective := by
  let roof : Segment.TopComponent (drawWord x height) := ⟨gapSegment order injective g, maximal⟩
  have member (q : Gap word) (under : (gapSegment order injective q).Within roof.val) :
      q ∈ blocks.columns i := by
    have same : topComponent checked (gapSegment order injective q) = roof :=
      topComponent_eq_of_within checked under
    have peak : topComponent checked (gapSegment order injective g) = roof :=
      topComponent_eq_of_within checked (Within.refl roof.val)
    exact blocks.mem_columns.mpr ((blocks.mem_columns.mp gm).trans ((top q g).mpr (same.trans peak.symm)).symm)
  obtain ⟨v, parity⟩ := blocks.exists_right_end_parity turns order injective stations checked
  obtain ⟨edge, under, atRight⟩ := (gapSegment order injective g).spanRight_attained
  obtain ⟨q, rfl⟩ := (gapSegment_bijective order injective).2 edge
  intro p pm a _ _ _ s edge
  have same := RayStationStack.coincident_point_parity order injective stations checked (edge.trans atRight.symm)
  rw [show (s.val + 1) % 2 = rightEndParity word q by
    cases dir : goingRight word q.val <;> simp [gapRight, rightEndParity, dir] at same ⊢ <;> omega]
  exact (parity q (member q under)).trans (parity p (member p pm)).symm

/-- An end child fixes the phase of a covered ceiling once all its
children have span parity. Any other visible gap is in an end child,
since visibility below the ceiling requires it to be outside the
ceiling's own span. -/
theorem _root_.MapFolding.RayFaceAccounting.CoveredCeilingChain.visibleGapsHaveSpanPhase_of_end_anchor
    {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
    {order : WordDrawingOrder x height} {injective : Function.Injective height}
    {g : Gap word} {m : Nat} (chain : CoveredCeilingChain order injective g m)
    (checked : check (drawWord x height) = true) (covered : GapCovered x height g)
    (parity : ∀ t, (chain.component t).val.val.ofBelowHeight.SpanSidesOpposite)
    (phase : ∀ t, (chain.component t).val.val.ofBelowHeight.VisibleGapsHaveSpanPhase order injective)
    {u : Fin (m + 1)} (outer : u = 0 ∨ u = Fin.last m)
    (anchor : ∀ s : WordPoint word, x s = (chain.component u).val.val.spanRight →
      (s.val + 1) % 2 = rightEndParity word g) :
    (gapSegment order injective g).VisibleGapsHaveSpanPhase order injective := by
  let root := gapSegment order injective g
  let child (t : Fin (m + 1)) := (chain.component t).val.val.ofBelowHeight
  obtain ⟨r₀, atR₀⟩ := span_right_word_point order injective (child 0)
  obtain ⟨rₘ, atRₘ⟩ := span_right_word_point order injective (child (Fin.last m))
  obtain ⟨edge, _, atLeft⟩ := (child 0).spanLeft_attained
  obtain ⟨q, rfl⟩ := (gapSegment_bijective order injective).2 edge
  obtain ⟨left, right⟩ := chain.span_eq_child_ends checked covered
  have roofLeft : x (gapLeft word q) = root.spanLeft :=
    atLeft.trans ((spans_ofBelowHeight _).1.trans left.symm)
  have roofRight : x rₘ = root.spanRight :=
    atRₘ.trans ((spans_ofBelowHeight _).2.trans right.symm)
  have leftDiff := parity 0 (gapLeft word q) r₀ atLeft atR₀
  have rightDiff := chain.spanSidesOpposite_of_children checked covered parity _ _ roofLeft roofRight
  have samePhase : (r₀.val + 1) % 2 = (rₘ.val + 1) % 2 := by omega
  have anchorRight : (rₘ.val + 1) % 2 = rightEndParity word g := by
    rcases outer with rfl | rfl
    · exact samePhase.symm.trans (anchor r₀ (atR₀.trans (spans_ofBelowHeight _).2))
    · exact anchor rₘ (atRₘ.trans (spans_ofBelowHeight _).2)
  have childUnder (t : Fin (m + 1)) {p : Gap word} (owned : (gapSegment order injective p).Within (child t)) :
      (gapSegment order injective p).Within root :=
    ((chain.mem_lowerColumns_iff_within checked).mp (chain.mem_lowerColumns.mpr ⟨t, owned⟩)).2
  intro p under a lo hi visible s atS
  have agree := RayStationStack.coincident_point_parity order injective
    (drawWord_stations_separate_of_check order checked) checked (atS.trans roofRight.symm)
  have sameRight : (s.val + 1) % 2 = (rₘ.val + 1) % 2 := by omega
  rw [sameRight]
  by_cases eq : p = g
  · subst p
    exact anchorRight
  have low : (gapSegment order injective p).height < root.height :=
    lt_of_le_of_ne under.height_le
      (fun same => eq (gapSegment_injective order injective (under.eq_of_height_eq checked same)))
  obtain ⟨t, own⟩ := chain.mem_lowerColumns.mp ((chain.mem_lowerColumns_iff_within checked).mpr ⟨low, under⟩)
  have seesRoof : ¬ (x (gapLeft word g) ≤ a ∧ a ≤ x (gapRight word g)) := by
    intro ⟨left, right⟩
    have high := visible g (Within.refl _) left right
    have lt : height (gapRun word p) < height (gapRun word g) := by
      simpa only [root, Segment.height, gapSegment_height] using low
    exact lt.not_ge high
  have visibleInChild (q : Gap word) (qm : (gapSegment order injective q).Within (child t))
      (left : x (gapLeft word q) ≤ a) (right : a ≤ x (gapRight word q)) :=
    visible q (childUnder t qm) left right
  by_cases aLeft : a < x (gapLeft word g)
  · have first := (chain.owner_at_ceiling_end checked own).1 (lo.trans aLeft.le)
    subst t
    exact samePhase.symm.trans (phase 0 p own a lo hi visibleInChild r₀ atR₀)
  · have aRight : x (gapRight word g) < a := by omega
    have last := (chain.owner_at_ceiling_end checked own).2 (aRight.le.trans hi)
    subst t
    exact phase (Fin.last m) p own a lo hi visibleInChild rₘ atRₘ

/-- The leftmost visible gap gives opposite folded sides at the two
extremes of a component with a consistent upper-boundary phase. -/
theorem _root_.MapFolding.RayDiagram.Segment.VisibleGapsHaveSpanPhase.spanSidesOpposite
    {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
    {order : WordDrawingOrder x height} {injective : Function.Injective height}
    {root : Segment (drawWord x height)}
    (phase : root.VisibleGapsHaveSpanPhase order injective)
    (checked : check (drawWord x height) = true) : root.SpanSidesOpposite := by
  classical
  let gaps := Finset.univ.filter fun p : Gap word =>
    (gapSegment order injective p).Within root ∧ x (gapLeft word p) = root.spanLeft
  obtain ⟨edge, under, atLeft⟩ := root.spanLeft_attained
  obtain ⟨p, rfl⟩ := (gapSegment_bijective order injective).2 edge
  have present : p ∈ gaps := Finset.mem_filter.mpr ⟨Finset.mem_univ _, under, atLeft⟩
  obtain ⟨g, gm, highest⟩ := Finset.exists_max_image gaps (fun q => height (gapRun word q)) ⟨p,present⟩
  obtain ⟨owned, aligned⟩ := (Finset.mem_filter.mp gm).2
  have visible (q : Gap word) (under : (gapSegment order injective q).Within root)
      (left : x (gapLeft word q) ≤ root.spanLeft) (_ : root.spanLeft ≤ x (gapRight word q)) :
      height (gapRun word q) ≤ height (gapRun word g) :=
    highest q (Finset.mem_filter.mpr ⟨Finset.mem_univ _, under, le_antisymm left (span_bounds under).1⟩)
  intro a b atA atB
  have hi := phase g owned root.spanLeft aligned.le (aligned.symm.trans_le (order.gaps g).le) visible b atB
  have lo := RayStationStack.coincident_point_parity order injective
    (drawWord_stations_separate_of_check order checked) checked (atA.trans aligned.symm)
  cases dir : goingRight word g.val <;>
    simp [gapLeft, rightEndParity, dir] at lo hi <;> omega

/-- A covered ceiling with a retained turn inherits the phase of the
lower child at that turn. -/
theorem _root_.MapFolding.RayFaceAccounting.CoveredCeilingChain.visibleGapsHaveSpanPhase_of_turn_port
    {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
    {order : WordDrawingOrder x height} {injective : Function.Injective height}
    {g : Gap word} {m : Nat} (chain : CoveredCeilingChain order injective g m)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true) (covered : GapCovered x height g)
    {j : Fin word.length} (turn : (word.get j).switchWalls = false)
    (incident : IncidentCut chain.lowerColumns g j)
    (phase : ∀ t, (chain.component t).val.val.ofBelowHeight.VisibleGapsHaveSpanPhase order injective) :
    (gapSegment order injective g).VisibleGapsHaveSpanPhase order injective := by
  have across : (portColumn g j = j.castSucc ∧ g = j.succ) ∨
      (portColumn g j = j.succ ∧ g = j.castSucc) := by
    rcases incident with ⟨same,_⟩ | ⟨same,_⟩
    · exact Or.inr ⟨ite_eq_left same, same.symm⟩
    · have ne : j.castSucc ≠ g := fun eq => Fin.castSucc_lt_succ.ne (eq.trans same.symm)
      exact Or.inl ⟨ite_eq_right ne, same.symm⟩
  have build (t : Fin (m + 1)) (outer : t = 0 ∨ t = Fin.last m) (own : chain.Owns t (portColumn g j)) :
      (gapSegment order injective g).VisibleGapsHaveSpanPhase order injective := by
    apply chain.visibleGapsHaveSpanPhase_of_end_anchor checked covered
      (fun t => (phase t).spanSidesOpposite checked) phase outer
    intro s atRight
    have below : (chain.component t).val.val.ofBelowHeight.height < height (gapRun word g) := by
      have cut := (mem_belowHeight.mp (chain.component t).val.val.runMem).2
      change (chain.component t).val.val.ofBelowHeight.height < (gapSegment order injective g).height at cut
      simpa only [Segment.height, gapSegment_height] using cut
    exact Segment.span_phase_at_turn stations checked turn across below own (phase t)
      (atRight.trans (spans_ofBelowHeight _).2.symm)
  rcases chain.incident_turn_port_at_end stations checked incident with ⟨left, _, _⟩ | ⟨right, _, _⟩
  · exact build 0 (Or.inl rfl) left
  · exact build (Fin.last m) (Or.inr rfl) right

/-- If one span edge is the ceiling's own endpoint, it anchors the
phase of the visible boundary through the children's span parities. -/
theorem _root_.MapFolding.RayFaceAccounting.CoveredCeilingChain.visibleGapsHaveSpanPhase_of_aligned_edge
    {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
    {order : WordDrawingOrder x height} {injective : Function.Injective height}
    {g : Gap word} {m : Nat} (chain : CoveredCeilingChain order injective g m)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true) (covered : GapCovered x height g)
    (phase : ∀ t, (chain.component t).val.val.ofBelowHeight.VisibleGapsHaveSpanPhase order injective)
    (aligned : (gapSegment order injective g).spanLeft = x (gapLeft word g) ∨
      (gapSegment order injective g).spanRight = x (gapRight word g)) :
    (gapSegment order injective g).VisibleGapsHaveSpanPhase order injective := by
  have parity t := (phase t).spanSidesOpposite checked
  have edges := chain.span_eq_child_ends checked covered
  apply chain.visibleGapsHaveSpanPhase_of_end_anchor checked covered parity phase (Or.inr rfl)
  intro s atRight
  have onRight := atRight.trans edges.2.symm
  rcases aligned with left | right
  · have diff := chain.spanSidesOpposite_of_children checked covered parity
      (gapLeft word g) s left.symm onRight
    cases dir : goingRight word g.val <;>
      simp [gapLeft, rightEndParity, dir] at diff ⊢ <;> omega
  · have same := RayStationStack.coincident_point_parity order injective stations checked (onRight.trans right)
    cases dir : goingRight word g.val <;>
      simp [gapRight, rightEndParity, dir] at same ⊢ <;> omega

/-- A span edge is anchored by the ceiling itself or by the phase of
a lower component that reaches beyond that end of the ceiling. -/
def SpanEdgeAnchor
    {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
    (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (g : Gap word) (left : Bool) : Prop :=
  let roof := gapSegment order injective g
  (if left then roof.spanLeft = roof.left else roof.spanRight = roof.right) ∨
    ∃ child : LowerComponent roof, child.val.ofBelowHeight.Within roof ∧
      (if left then child.val.spanLeft ≤ roof.left ∧ roof.left < child.val.spanRight
        else child.val.spanLeft < roof.right ∧ roof.right ≤ child.val.spanRight) ∧
      child.val.ofBelowHeight.VisibleGapsHaveSpanPhase order injective ∧
      ∀ s : WordPoint word, x s = child.val.spanRight → (s.val + 1) % 2 = rightEndParity word g

/-- Once both edges are anchored, every visible gap has the ceiling's
right-end phase. A gap visible beyond the ceiling belongs to the
anchoring child at that edge. -/
theorem visibleGapsHaveSpanPhase_of_edge_anchors
    {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
    {order : WordDrawingOrder x height} {injective : Function.Injective height}
    (checked : check (drawWord x height) = true) {g : Gap word}
    (left : SpanEdgeAnchor order injective g true)
    (right : SpanEdgeAnchor order injective g false) :
    (gapSegment order injective g).VisibleGapsHaveSpanPhase order injective := by
  let seg := gapSegment order injective
  let roof := seg g
  have stations : ∀ {s t}, IsStation word s → x s = x t → s = t :=
    drawWord_stations_separate_of_check order checked
  have rootPhase (s : WordPoint word) (atRight : x s = roof.spanRight) :
      (s.val + 1) % 2 = rightEndParity word g := by
    rcases right with aligned | ⟨child,under,reaches,_,phase⟩
    · have same := RayStationStack.coincident_point_parity order injective stations checked (atRight.trans aligned)
      cases dir : goingRight word g.val <;> simp [gapRight, rightEndParity, dir] at same ⊢ <;> omega
    · exact phase s (atRight.trans ((span_edges_of_reaching_child checked child under).2 reaches))
  intro p under a lo hi visible s atRight
  have rightSide := rootPhase s atRight
  rw [rightSide]
  by_cases eq : p = g
  · exact congrArg (rightEndParity word) eq.symm
  have noRoof : ¬ (roof.left ≤ a ∧ a ≤ roof.right) := by
    rintro ⟨left, right⟩
    have high := visible g (Within.refl _) left right
    have same : (seg p).height = roof.height := le_antisymm under.height_le
      (by simpa only [roof, seg, Segment.height, gapSegment_height] using high)
    exact eq (gapSegment_injective order injective (under.eq_of_height_eq checked same))
  obtain ⟨child, own, near⟩ := Segment.exists_lower_component_of_within checked under
    (fun same => eq (gapSegment_injective order injective same))
  have span := span_bounds own
  have there (anchor : LowerComponent roof) (inside : anchor.val.ofBelowHeight.Within roof)
      (eq : child = anchor) (phase : anchor.val.ofBelowHeight.VisibleGapsHaveSpanPhase order injective)
      (anchorPhase : ∀ s : WordPoint word, x s = anchor.val.spanRight → (s.val + 1) % 2 = rightEndParity word g) :
      rightEndParity word g = rightEndParity word p := by
    have owned : (seg p).Within anchor.val.ofBelowHeight := eq ▸ own
    obtain ⟨right,edge⟩ := span_right_word_point order injective anchor.val.ofBelowHeight
    have point := anchorPhase right (edge.trans (spans_ofBelowHeight _).2)
    have within (q : Gap word) (qm : (seg q).Within anchor.val.ofBelowHeight)
        (lo' : x (gapLeft word q) ≤ a) (hi' : a ≤ x (gapRight word q)) :=
      visible q (qm.trans inside) lo' hi'
    exact point.symm.trans (phase p owned a lo hi within right edge)
  by_cases aLeft : a < roof.left
  · rcases left with aligned | ⟨anchor,inside,reaches,phase,anchorPhase⟩
    · have reaches := (span_bounds under).1
      rw [aligned] at reaches
      exact (aLeft.not_ge (reaches.trans lo)).elim
    · have eq : child = anchor := by
        by_contra ne
        have separated := below_top_spans_separated checked ne
        have onLeft : child.val.spanLeft < roof.left :=
          ((spans_ofBelowHeight _).1.symm.trans_le span.1).trans_lt (lo.trans_lt aLeft)
        change anchor.val.spanLeft ≤ roof.left ∧ roof.left < anchor.val.spanRight at reaches
        exact separated.elim (fun h => near.2.not_ge (h.trans reaches.1))
          (fun h => onLeft.not_ge (reaches.2.le.trans h))
      exact there anchor inside eq phase anchorPhase
  · have aRight : roof.right < a := by omega
    rcases right with aligned | ⟨anchor,inside,reaches,phase,anchorPhase⟩
    · have reaches := (span_bounds under).2
      rw [aligned] at reaches
      exact (aRight.not_ge (hi.trans reaches)).elim
    · have eq : child = anchor := by
        by_contra ne
        have separated := below_top_spans_separated checked ne
        have onRight : roof.right < child.val.spanRight :=
          (aRight.trans_le (hi.trans span.2)).trans_eq (spans_ofBelowHeight _).2
        change anchor.val.spanLeft < roof.right ∧ roof.right ≤ anchor.val.spanRight at reaches
        exact separated.elim (fun h => onRight.not_ge (h.trans reaches.1.le))
          (fun h => near.1.not_ge (reaches.2.trans h))
      exact there anchor inside eq phase anchorPhase

/-- A lower turn port anchors the edge of its ceiling on the visible
boundary of the attaching child. -/
theorem SpanEdgeAnchor.of_lower_turn
    {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
    {order : WordDrawingOrder x height} {injective : Function.Injective height}
    (checked : check (drawWord x height) = true) {g p : Gap word} {b : Bool}
    {j : Fin word.length} (turn : (word.get j).switchWalls = false)
    (across : (p = j.castSucc ∧ g = j.succ) ∨ (p = j.succ ∧ g = j.castSucc))
    (marker : x (markerPoint j) = if b then x (gapLeft word g) else x (gapRight word g))
    (low : height (gapRun word p) < height (gapRun word g))
    (phase : ∀ child : LowerComponent (gapSegment order injective g),
      child.val.ofBelowHeight.Within (gapSegment order injective g) →
        child.val.ofBelowHeight.VisibleGapsHaveSpanPhase order injective) :
    SpanEdgeAnchor order injective g b := by
  let seg := gapSegment order injective
  have ov : GapOverlap x p g := by
    rcases across with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact RayStationStack.incident_gaps_overlap_of_turn order turn
    · exact (RayStationStack.incident_gaps_overlap_of_turn order turn).symm
  have lowSegment : (seg p).height < (seg g).height := by
    simpa only [seg, Segment.height, gapSegment_height] using low
  have under := Within.of_overlap lowSegment.le ov
  obtain ⟨child, owned, _⟩ := Segment.exists_lower_component_of_within checked under
    (fun eq => lowSegment.ne (congrArg Segment.height eq))
  have childLow := (mem_belowHeight.mp child.val.runMem).2
  have inside : child.val.ofBelowHeight.Within (seg g) := by
    rcases owned.containers_chain under with yes | tooHigh
    · exact yes
    · exact (childLow.not_ge tooHigh.height_le).elim
  have bounds := span_bounds owned
  rw [(spans_ofBelowHeight _).1, (spans_ofBelowHeight _).2] at bounds
  have atPort := (marker_at_end_of_incident_gap (x := x) (across.imp And.left And.left)).imp Eq.symm Eq.symm
  have reaching : (if b then child.val.spanLeft ≤ (seg g).left ∧ (seg g).left < child.val.spanRight
      else child.val.spanLeft < (seg g).right ∧ (seg g).right ≤ child.val.spanRight) := by
    cases b
    · simp only [Bool.false_eq_true, ite_false] at marker ⊢
      have atRight : x (gapRight word p) = x (gapRight word g) :=
        (atPort.resolve_left (fun eq => (show x (gapLeft word p) < x (gapRight word g) from ov.1).ne
          (eq.trans marker))).trans marker
      exact ⟨bounds.1.trans_lt ov.1, atRight.symm.trans_le bounds.2⟩
    · simp only [ite_true] at marker ⊢
      have atLeft : x (gapLeft word p) = x (gapLeft word g) :=
        (atPort.resolve_right (fun eq => (show x (gapLeft word g) < x (gapRight word p) from ov.2).ne
          (eq.trans marker).symm)).trans marker
      exact ⟨bounds.1.trans_eq atLeft, ov.2.trans_le bounds.2⟩
  refine Or.inr ⟨child,inside,reaching,phase child inside,?_⟩
  intro s edge
  change child.val.ofBelowHeight.height < (seg g).height at childLow
  exact Segment.span_phase_at_turn (drawWord_stations_separate_of_check order checked)
    checked turn across (by simpa only [seg, Segment.height, gapSegment_height] using childLow)
    owned (phase child inside) (edge.trans (spans_ofBelowHeight _).2.symm)

/-- An edge is aligned with the ceiling or is incident to a turn
that attaches to a lower gap. -/
def GapEdgeHasAnchor
    {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
    (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (g : Gap word) (b : Bool) : Prop :=
  let roof := gapSegment order injective g
  (if b then roof.spanLeft = roof.left else roof.spanRight = roof.right) ∨
    ∃ (j : Fin word.length) (p : Gap word), (word.get j).switchWalls = false ∧
      ((p = j.castSucc ∧ g = j.succ) ∨ (p = j.succ ∧ g = j.castSucc)) ∧
      x (markerPoint j) = (if b then roof.left else roof.right) ∧
      height (gapRun word p) < height (gapRun word g)

theorem GapEdgeHasAnchor.spanEdgeAnchor
    {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
    {order : WordDrawingOrder x height} {injective : Function.Injective height}
    {g : Gap word} {b : Bool} (anchor : GapEdgeHasAnchor order injective g b)
    (checked : check (drawWord x height) = true)
    (phase : ∀ child : LowerComponent (gapSegment order injective g),
      child.val.ofBelowHeight.Within (gapSegment order injective g) →
        child.val.ofBelowHeight.VisibleGapsHaveSpanPhase order injective) :
    SpanEdgeAnchor order injective g b := by
  rcases anchor with aligned | ⟨j,p,turn,across,marker,low⟩
  · exact Or.inl aligned
  · exact SpanEdgeAnchor.of_lower_turn checked turn across marker low phase

/-- An incident ray anchors the edge that contains its marker, even
when the ceiling is a proper lower component. -/
theorem GapEdgeHasAnchor.of_incident_ray
    {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
    {order : WordDrawingOrder x height} {injective : Function.Injective height}
    (checked : check (drawWord x height) = true) {g : Gap word}
    {j : Fin word.length} (incident : GapIncident g j) {b : Bool}
    (marker : x (markerPoint j) = if b then x (gapLeft word g) else x (gapRight word g))
    (ray : (word.get j).switchWalls = true) :
    GapEdgeHasAnchor order injective g b := by
  have level : height (gapRun word g) ≤ height (gapRun word j.castSucc) := by
    rcases incident with rfl | rfl
    · exact le_rfl
    · rw [ray_same_run j ray]
  have aligned := Segment.span_edges_of_endpoint_ray (order := order) (injective := injective) checked ray level
  apply Or.inl
  cases b
  · exact aligned.2 (by simpa using marker.symm)
  · exact aligned.1 (by simpa using marker.symm)

/-- With ray endpoints and no immediate east-west valley, each gap
has at least one anchored edge at any height. -/
theorem exists_gap_edge_anchor_of_no_east_west
    {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
    {order : WordDrawingOrder x height} {injective : Function.Injective height}
    (checked : check (drawWord x height) = true) (g : Gap word)
    (head : word.head?.any Junction.switchWalls = true)
    (tail : word.getLast?.any Junction.switchWalls = true)
    (noEW : ¬ [Junction.east, Junction.west] <:+: word) :
    ∃ b, GapEdgeHasAnchor order injective g b := by
  have previous (j : Fin word.length) (left : j.succ = g) :
      x (markerPoint j) = if goingRight word g.val then x (gapLeft word g) else x (gapRight word g) := by
    have idx : j.val + 1 = g.val := congrArg Fin.val left
    have point : markerPoint j = g.castSucc := Fin.ext idx
    rw [point]
    cases dir : goingRight word g.val <;> simp [gapLeft, gapRight, dir]
  have following (k : Fin word.length) (right : k.castSucc = g) :
      x (markerPoint k) = if !goingRight word g.val then x (gapLeft word g) else x (gapRight word g) := by
    have idx : k.val = g.val := congrArg Fin.val right
    have point : markerPoint k = g.succ := Fin.ext (congrArg (· + 1) idx)
    rw [point]
    cases dir : goingRight word g.val <;> simp [gapLeft, gapRight, dir]
  have nonempty : word ≠ [] := by rintro rfl; simp at head
  have length := List.length_pos_of_ne_nil nonempty
  by_cases initial : g = 0
  · let k : Fin word.length := ⟨0,length⟩
    have ray : (word.get k).switchWalls = true := by
      simpa [k, List.head?_eq_getElem?, List.getElem?_eq_getElem length] using head
    have before : k.castSucc = g := initial.symm
    exact ⟨_, GapEdgeHasAnchor.of_incident_ray checked (Or.inl before.symm) (following k before) ray⟩
  by_cases final : g = Fin.last word.length
  · let j : Fin word.length := ⟨word.length-1,by omega⟩
    have ray : (word.get j).switchWalls = true := by
      simpa [j, List.getLast?_eq_some_getLast nonempty, List.getLast_eq_getElem] using tail
    have before : j.succ = g := (Fin.ext (by change word.length-1+1=word.length; omega)).trans final.symm
    exact ⟨_, GapEdgeHasAnchor.of_incident_ray checked (Or.inr before.symm) (previous j before) ray⟩
  have positive : 0 < g.val := Nat.pos_of_ne_zero (fun eq => initial (Fin.ext eq))
  have bounded : g.val < word.length :=
    lt_of_le_of_ne (Nat.le_of_lt_succ g.isLt) (fun eq => final (Fin.ext eq))
  let j : Fin word.length := ⟨g.val-1,by omega⟩
  let k : Fin word.length := ⟨g.val,bounded⟩
  have left : j.succ = g := Fin.ext (by change g.val-1+1=g.val; omega)
  have right : k.castSucc = g := rfl
  have west (label : word.get j = .west) :
      GapEdgeHasAnchor order injective g (goingRight word g.val) := by
    refine Or.inr ⟨j,j.castSucc,by rw [label]; rfl,Or.inl ⟨rfl,left.symm⟩,previous j left,?_⟩
    exact left ▸ order.west j label
  have east (label : word.get k = .east) :
      GapEdgeHasAnchor order injective g (!goingRight word g.val) := by
    refine Or.inr ⟨k,k.succ,by rw [label]; rfl,Or.inr ⟨rfl,right.symm⟩,following k right,?_⟩
    exact right ▸ order.east k label
  cases labelJ : word.get j
  · exact ⟨_, GapEdgeHasAnchor.of_incident_ray checked (Or.inr left.symm) (previous j left) (labelJ ▸ rfl)⟩
  · exact ⟨_, GapEdgeHasAnchor.of_incident_ray checked (Or.inr left.symm) (previous j left) (labelJ ▸ rfl)⟩
  · cases labelK : word.get k
    · exact ⟨_, GapEdgeHasAnchor.of_incident_ray checked (Or.inl right.symm) (following k right) (labelK ▸ rfl)⟩
    · exact ⟨_, GapEdgeHasAnchor.of_incident_ray checked (Or.inl right.symm) (following k right) (labelK ▸ rfl)⟩
    · exact ⟨_,east labelK⟩
    · have adjacent : j.val + 1 = k.val := congrArg Fin.val (left.trans right.symm)
      apply (noEW (List.infix_iff_getElem?.mpr ⟨j.val, by simp; have := k.isLt; omega,?_⟩)).elim
      intro i hi
      have small : i < 2 := hi
      interval_cases i
      · simp [← List.get_eq_getElem, labelJ]
      · rw [Nat.add_comm 1 j.val,adjacent,List.getElem?_eq_getElem k.isLt,← List.get_eq_getElem,labelK]
        rfl
  · exact ⟨_,west labelJ⟩

/-- A ray or a turn incident to a maximal gap anchors the
corresponding edge. -/
theorem GapEdgeHasAnchor.of_incident_top
    {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
    {order : WordDrawingOrder x height} {injective : Function.Injective height}
    (checked : check (drawWord x height) = true) {g : Gap word}
    (top : (gapSegment order injective g).IsTop) {b : Bool} {j : Fin word.length}
    (incident : GapIncident g j)
    (marker : x (markerPoint j) = if b then x (gapLeft word g) else x (gapRight word g)) :
    GapEdgeHasAnchor order injective g b := by
  let seg := gapSegment order injective
  cases kind : (word.get j).switchWalls
  · obtain ⟨p, across, ne, overlaps⟩ : ∃ p,
      ((p = j.castSucc ∧ g = j.succ) ∨ (p = j.succ ∧ g = j.castSucc)) ∧ p ≠ g ∧ GapOverlap x p g := by
      have both := RayStationStack.incident_gaps_overlap_of_turn order kind
      rcases incident with rfl | rfl
      · exact ⟨j.succ, Or.inr ⟨rfl,rfl⟩, Fin.castSucc_lt_succ.ne', both.symm⟩
      · exact ⟨j.castSucc, Or.inl ⟨rfl,rfl⟩, Fin.castSucc_lt_succ.ne, both⟩
    have low : (seg p).height < (seg g).height := by
      by_contra! high
      exact ne (gapSegment_injective order injective
        (top _ (Within.of_overlap high overlaps.symm)).symm)
    exact Or.inr ⟨j,p,kind,across,marker,
      by simpa only [seg, Segment.height, gapSegment_height] using low⟩
  · exact GapEdgeHasAnchor.of_incident_ray checked incident marker kind

/-- At a nonterminal maximal gap each endpoint is a ray or a turn.
A ray bounds the span at that endpoint, while an incident turn must
attach to a lower child. -/
theorem GapEdgeHasAnchor.of_nonterminal_top
    {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
    {order : WordDrawingOrder x height} {injective : Function.Injective height}
    (checked : check (drawWord x height) = true) {g : Gap word}
    (head : g ≠ 0) (tail : g ≠ Fin.last word.length)
    (top : (gapSegment order injective g).IsTop) (b : Bool) : GapEdgeHasAnchor order injective g b := by
  let point := if b then gapLeft word g else gapRight word g
  have endpoint : point = g.castSucc ∨ point = g.succ := by
    cases b <;> cases travel : goingRight word g.val <;> simp [point, gapLeft, gapRight, travel]
  obtain ⟨j, incident, atPoint⟩ := CoveredCeilingChain.exists_cut_at_gap_endpoint head tail endpoint
  have marker : x (markerPoint j) = if b then x (gapLeft word g) else x (gapRight word g) := by
    rw [atPoint]
    cases b <;> rfl
  exact GapEdgeHasAnchor.of_incident_top checked top incident marker

/-- A nonterminal maximal ceiling gets its upper-boundary phase from
the phases of its lower children. -/
theorem visibleGapsHaveSpanPhase_of_nonterminal_top
    {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
    {order : WordDrawingOrder x height} {injective : Function.Injective height}
    (checked : check (drawWord x height) = true) {g : Gap word}
    (head : g ≠ 0) (tail : g ≠ Fin.last word.length)
    (top : (gapSegment order injective g).IsTop)
    (phase : ∀ child : LowerComponent (gapSegment order injective g),
      child.val.ofBelowHeight.Within (gapSegment order injective g) →
        child.val.ofBelowHeight.VisibleGapsHaveSpanPhase order injective) :
    (gapSegment order injective g).VisibleGapsHaveSpanPhase order injective := by
  have anchor (b : Bool) := GapEdgeHasAnchor.of_nonterminal_top checked head tail top b
  exact visibleGapsHaveSpanPhase_of_edge_anchors checked
    ((anchor true).spanEdgeAnchor checked phase) ((anchor false).spanEdgeAnchor checked phase)

/-- A spanning gap supplies its phase to the visible boundary of its
component, since any visible point of the component also meets the
component's highest gap. -/
theorem Segment.visibleGapsHaveSpanPhase_of_endpoint_span
    {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
    {order : WordDrawingOrder x height} {injective : Function.Injective height} {g : Gap word}
    (checked : check (drawWord x height) = true)
    (left : (gapSegment order injective g).spanLeft = x (gapLeft word g))
    (right : (gapSegment order injective g).spanRight = x (gapRight word g)) :
    (gapSegment order injective g).VisibleGapsHaveSpanPhase order injective := by
  intro p under a lo hi visible s atRight
  have edges := span_bounds under
  have ge := visible g (Within.refl _) ((left.symm.trans_le edges.1).trans lo) (hi.trans (edges.2.trans_eq right))
  have le := under.height_le
  have same : (gapSegment order injective p).height = (gapSegment order injective g).height :=
    le_antisymm le (by simpa only [Segment.height, gapSegment_height] using ge)
  have eq := gapSegment_injective order injective (under.eq_of_height_eq checked same)
  subst p
  have parity := RayStationStack.coincident_point_parity order injective
    (drawWord_stations_separate_of_check order checked) checked (atRight.trans right)
  cases dir : goingRight word g.val <;> simp [gapRight, rightEndParity, dir] at parity ⊢ <;> omega

/-- Coverage makes a single anchored edge sufficient once the lower
components have visible phases. -/
theorem _root_.MapFolding.RayFaceAccounting.CoveredCeilingChain.visibleGapsHaveSpanPhase_of_one_edge
    {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
    {order : WordDrawingOrder x height} {injective : Function.Injective height}
    {g : Gap word} {m : Nat} (chain : CoveredCeilingChain order injective g m)
    (checked : check (drawWord x height) = true) (covered : GapCovered x height g)
    (phase : ∀ t, (chain.component t).val.val.ofBelowHeight.VisibleGapsHaveSpanPhase order injective)
    {b : Bool} (anchor : SpanEdgeAnchor order injective g b) :
    (gapSegment order injective g).VisibleGapsHaveSpanPhase order injective := by
  rcases anchor with aligned | ⟨child,_,reaches,_,atSpan⟩
  · exact chain.visibleGapsHaveSpanPhase_of_aligned_edge
      (drawWord_stations_separate_of_check order checked) checked covered phase
      (by cases b; exact Or.inr aligned; exact Or.inl aligned)
  let roof := gapSegment order injective g
  have meet : MeetsCeiling roof child := by
    have width := roof.nonempty checked
    cases b
    · change child.val.spanLeft < roof.right ∧ roof.right ≤ child.val.spanRight at reaches
      exact ⟨reaches.1, width.trans_le reaches.2⟩
    · change child.val.spanLeft ≤ roof.left ∧ roof.left < child.val.spanRight at reaches
      exact ⟨reaches.1.trans_lt width,reaches.2⟩
  obtain ⟨t, atT⟩ := chain.component.surjective ⟨child,meet⟩
  have childAt : (chain.component t).val = child := congrArg Subtype.val atT
  have outer : t = 0 ∨ t = Fin.last m := by
    cases b
    · change child.val.spanLeft < roof.right ∧ roof.right ≤ child.val.spanRight at reaches
      obtain ⟨s, below, atRight⟩ := child.val.ofBelowHeight.spanRight_attained
      obtain ⟨p, rfl⟩ := (gapSegment_bijective order injective).2 s
      have own : chain.Owns t p := by
        change (gapSegment order injective p).Within (chain.component t).val.val.ofBelowHeight
        rw [childAt]
        exact below
      have finish : x (gapRight word p) = child.val.spanRight := atRight.trans (spans_ofBelowHeight _).2
      exact Or.inr ((chain.owner_at_ceiling_end checked own).2 (reaches.2.trans_eq finish.symm))
    · change child.val.spanLeft ≤ roof.left ∧ roof.left < child.val.spanRight at reaches
      obtain ⟨s, below, atLeft⟩ := child.val.ofBelowHeight.spanLeft_attained
      obtain ⟨p, rfl⟩ := (gapSegment_bijective order injective).2 s
      have own : chain.Owns t p := by
        change (gapSegment order injective p).Within (chain.component t).val.val.ofBelowHeight
        rw [childAt]
        exact below
      have start : x (gapLeft word p) = child.val.spanLeft := atLeft.trans (spans_ofBelowHeight _).1
      exact Or.inl ((chain.owner_at_ceiling_end checked own).1 (start.trans_le reaches.1))
  exact chain.visibleGapsHaveSpanPhase_of_end_anchor checked covered
    (fun t => (phase t).spanSidesOpposite checked) phase outer
    (fun s edge => atSpan s (childAt ▸ edge))

/-- Only the initial gap lies on the word-start side of its empty cut. -/
theorem CeilingCut.span_edge_at_initial_endpoint
    {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
    (cut : CeilingCut x (0 : Gap word))
    (order : WordDrawingOrder x height) (injective : Function.Injective height) :
    (gapSegment order injective (0 : Gap word)).spanLeft = x (0 : WordPoint word) := by
  let g : Gap word := 0
  let roof := gapSegment order injective g
  have heading : goingRight word 0 = true := rfl
  have front : gapLeft word g = 0 := by simp [gapLeft, heading, g]
  have left : roof.spanLeft = x (0 : WordPoint word) := by
    rw [← front]
    apply le_antisymm (span_bounds (Within.refl roof)).1
    obtain ⟨edge, _, atEdge⟩ := roof.spanLeft_attained
    obtain ⟨p, rfl⟩ := (gapSegment_bijective order injective).2 edge
    rw [← atEdge]
    by_cases same : p = g
    · exact same.symm ▸ le_rfl
    have after : 0 < (gapLeft word p).val := by
      have positive := Nat.pos_of_ne_zero (fun eq => same (Fin.ext eq))
      cases travel : goingRight word p.val <;> simp [gapLeft, travel, positive]
    have side := cut.word_point_le_iff order (gapLeft word p)
    have outside : cut.left < x (gapLeft word p) := by
      apply lt_of_not_ge
      intro near
      have idx := side.mp near
      have before : (gapLeft word p).val ≤ 0 := by
        simpa only [Fin.val_zero, heading, ite_true] using idx
      exact after.not_ge before
    exact cut.inside.1.trans outside.le
  exact left

private theorem covered_child_within_ceiling
    {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
    {order : WordDrawingOrder x height} {injective : Function.Injective height}
    {g : Gap word} {m : Nat} (chain : CoveredCeilingChain order injective g m)
    (checked : check (drawWord x height) = true) (t : Fin (m + 1)) :
    (chain.component t).val.val.ofBelowHeight.Within (gapSegment order injective g) := by
  obtain ⟨p,read⟩ := (gapSegment_bijective order injective).2 (chain.component t).val.val.ofBelowHeight
  have own : chain.Owns t p := by
    change (gapSegment order injective p).Within (chain.component t).val.val.ofBelowHeight
    rw [show gapSegment order injective p = _ from read]
    exact Within.refl _
  exact read ▸ ((chain.mem_lowerColumns_iff_within checked).mp
    (chain.mem_lowerColumns.mpr ⟨t,own⟩)).2

/-- Once the lower components have visible phases, a maximal gap
inherits a visible phase at both terminal and internal positions. -/
theorem visibleGapsHaveSpanPhase_of_top
    {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
    {order : WordDrawingOrder x height} {injective : Function.Injective height}
    (checked : check (drawWord x height) = true) {g : Gap word}
    (top : (gapSegment order injective g).IsTop)
    (phase : ∀ child : LowerComponent (gapSegment order injective g),
      child.val.ofBelowHeight.Within (gapSegment order injective g) →
        child.val.ofBelowHeight.VisibleGapsHaveSpanPhase order injective) :
    (gapSegment order injective g).VisibleGapsHaveSpanPhase order injective := by
  let seg := gapSegment order injective
  have stations : ∀ {s t}, IsStation word s → x s = x t → s = t :=
    drawWord_stations_separate_of_check order checked
  have fromEnd {b : Bool} (inside : SpanEdgeAnchor order injective g b)
      (outside : ¬ GapCovered x height g → SpanEdgeAnchor order injective g (!b)) :
      (seg g).VisibleGapsHaveSpanPhase order injective := by
    by_cases cover : GapCovered x height g
    · obtain ⟨m,⟨chain⟩⟩ := exists_covered_ceiling_chain order injective stations checked cover
      apply chain.visibleGapsHaveSpanPhase_of_one_edge checked cover _ inside
      intro t
      exact phase _ (covered_child_within_ceiling chain checked t)
    · have other := outside cover
      cases b
      · exact visibleGapsHaveSpanPhase_of_edge_anchors checked other inside
      · exact visibleGapsHaveSpanPhase_of_edge_anchors checked inside other
  have cutOfUncovered (cover : ¬ GapCovered x height g) : Nonempty (CeilingCut x g) := by
    obtain ⟨blocks, topBlock⟩ := exists_blocks false order injective stations checked
    let i := blocks.index g
    have gm : g ∈ blocks.columns i := blocks.mem_columns.mpr rfl
    have rootEq : (topComponent checked (seg g)).val = seg g := (top _ (within_topComponent checked _)).symm
    have highest (p : Gap word) (mem : p ∈ blocks.columns i) (ne : p ≠ g) :
        height (gapRun word p) < height (gapRun word g) := by
      have same := (topBlock p g).mp (blocks.mem_columns.mp mem).symm
      have under := within_topComponent checked (seg p)
      rw [same,rootEq] at under
      have low := lt_of_le_of_ne under.height_le
        (fun eq => ne (gapSegment_injective order injective (under.eq_of_height_eq checked eq)))
      simpa only [seg,Segment.height,gapSegment_height] using low
    exact blocks.exists_ceiling_cut_of_uncovered order gm cover highest
  by_cases empty : word = []
  · subst word
    obtain ⟨l,_,atL⟩ := (seg g).spanLeft_attained
    obtain ⟨r,_,atR⟩ := (seg g).spanRight_attained
    obtain ⟨p,rfl⟩ := (gapSegment_bijective order injective).2 l
    obtain ⟨q,rfl⟩ := (gapSegment_bijective order injective).2 r
    have only (p : Gap ([] : List Junction)) : p = g := by
      apply Fin.ext
      have hp := p.isLt
      have hg := g.isLt
      simp only [List.length_nil] at hp hg
      omega
    have sameP := only p
    have sameQ := only q
    exact Segment.visibleGapsHaveSpanPhase_of_endpoint_span checked
      (sameP ▸ atL.symm) (sameQ ▸ atR.symm)
  have length := List.length_pos_of_ne_nil empty
  by_cases initial : g = 0
  · subst g
    let j : Fin word.length := ⟨0,length⟩
    have right := GapEdgeHasAnchor.of_incident_top checked top (b := false)
      (j := j) (Or.inl rfl) (by rfl)
    apply fromEnd (right.spanEdgeAnchor checked phase)
    intro cover
    obtain ⟨cut⟩ := cutOfUncovered cover
    exact Or.inl (cut.span_edge_at_initial_endpoint order injective)
  by_cases final : g = Fin.last word.length
  · subst g
    let j : Fin word.length := ⟨word.length-1,by omega⟩
    have last : j.succ = Fin.last word.length := Fin.ext (by change word.length-1+1=word.length; omega)
    have index : j.val + 1 = word.length := congrArg Fin.val last
    have atStart : markerPoint j = (Fin.last word.length).castSucc := Fin.ext index
    let b := goingRight word word.length
    have marker : x (markerPoint j) =
        if b then x (gapLeft word (Fin.last word.length)) else x (gapRight word (Fin.last word.length)) := by
      rw [atStart]
      let g := Fin.last word.length
      change x g.castSucc = if b then x (if b then g.castSucc else g.succ)
        else x (if b then g.succ else g.castSucc)
      cases b <;> rfl
    have inside := (GapEdgeHasAnchor.of_incident_top checked top (Or.inr last.symm) marker).spanEdgeAnchor checked phase
    apply fromEnd inside
    intro cover
    obtain ⟨cut⟩ := cutOfUncovered cover
    have outside := cut.span_edge_at_final_endpoint order injective
    change (if b then (seg (Fin.last word.length)).spanRight = x (Fin.last word.length).succ
      else (seg (Fin.last word.length)).spanLeft = x (Fin.last word.length).succ) at outside
    apply Or.inl
    let g := Fin.last word.length
    change if !b then (seg g).spanLeft = x (if b then g.castSucc else g.succ)
      else (seg g).spanRight = x (if b then g.succ else g.castSucc)
    cases dir : b <;> simpa [dir,g] using outside
  exact visibleGapsHaveSpanPhase_of_nonterminal_top checked initial final top phase

/-- Span parity of all maximal gaps follows from visible phases for
the proper lower components. -/
theorem checkedSpanSides_of_lower_visible_phases (word : List Junction)
    (lower : ∀ (x : WordPoint word → Nat) (height : RunIndex word → Nat)
      (order : WordDrawingOrder x height) (injective : Function.Injective height),
      check (drawWord x height) = true → ∀ s : Segment (drawWord x height),
        ¬ s.IsTop → s.VisibleGapsHaveSpanPhase order injective) :
    CheckedSpanSides word := by
  intro x height order injective checked g top
  apply (visibleGapsHaveSpanPhase_of_top checked top ?_).spanSidesOpposite checked
  intro child inside
  apply lower x height order injective checked
  intro isTop
  have same := isTop _ inside
  have low := (mem_belowHeight.mp child.val.runMem).2
  exact low.ne (congrArg Segment.height same)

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
private theorem child_side_phase_at_boundary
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

private theorem uncovered_span_edge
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

private theorem span_end_phase_of_uncovered_and_children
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

/-- The proper lower phases determine the visible phase of an
uncovered ceiling. -/
theorem visibleGapsHaveSpanPhase_of_uncovered
    {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
    {order : WordDrawingOrder x height} {injective : Function.Injective height}
    (checked : check (drawWord x height) = true) {g : Gap word}
    (uncovered : ¬ GapCovered x height g)
    (phase : ∀ child : LowerComponent (gapSegment order injective g),
      child.val.ofBelowHeight.Within (gapSegment order injective g) →
        child.val.ofBelowHeight.VisibleGapsHaveSpanPhase order injective) :
    (gapSegment order injective g).VisibleGapsHaveSpanPhase order injective := by
  have parity child inside := (phase child inside).spanSidesOpposite checked
  apply visibleGapsHaveSpanPhase_of_edge_anchors checked
  · rcases uncovered_span_edge checked uncovered parity true with aligned | ⟨child,inside,⟨_,lo,hi⟩,atEdge⟩
    · exact Or.inl aligned
    · exact Or.inr ⟨child,inside,⟨lo,hi⟩,phase child inside,atEdge⟩
  · rcases uncovered_span_edge checked uncovered parity false with aligned | ⟨child,inside,⟨_,lo,hi⟩,atEdge⟩
    · exact Or.inl aligned
    · exact Or.inr ⟨child,inside,⟨lo,hi⟩,phase child inside,atEdge⟩

/-- A covered ceiling with contacts can be aligned with its two end
children at the first and last contacts. -/
theorem _root_.MapFolding.RayFaceAccounting.CoveredCeilingChain.visibleGapsHaveSpanPhase_of_contacts
    {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
    {order : WordDrawingOrder x height} {injective : Function.Injective height}
    {g : Gap word} {m : Nat} (chain : CoveredCeilingChain order injective g m)
    (checked : check (drawWord x height) = true) (covered : GapCovered x height g) (positive : 0 < m)
    (phase : ∀ i, (chain.component i).val.val.ofBelowHeight.VisibleGapsHaveSpanPhase order injective) :
    (gapSegment order injective g).VisibleGapsHaveSpanPhase order injective := by
  let roof := gapSegment order injective g
  let left := (chain.component 0).val
  let right := (chain.component (Fin.last m)).val
  obtain ⟨lo,hi⟩ := chain.span_eq_child_ends checked covered
  have roofBounds := span_bounds (Within.refl roof)
  let first : Fin m := ⟨0,positive⟩
  let last : Fin m := ⟨m-1,by omega⟩
  have idx : last.succ = Fin.last m := Fin.ext (by change m - 1 + 1 = m; omega)
  have left_contact : left.val.spanRight = x (markerPoint (chain.ray first).val) := chain.leftEnd first
  have right_contact : right.val.spanLeft = x (markerPoint (chain.ray last).val) := by
    change (chain.component (Fin.last m)).val.val.spanLeft = _
    rw [← idx]
    exact chain.rightStart last
  have leftInside : roof.left < left.val.spanRight ∧ left.val.spanRight < roof.right := by
    rw [left_contact]
    exact (chain.ray first).property.2.1
  have rightInside : roof.left < right.val.spanLeft ∧ right.val.spanLeft < roof.right := by
    rw [right_contact]
    exact (chain.ray last).property.2.1
  have atLeft : left.val.spanLeft ≤ roof.left := lo.symm.trans_le roofBounds.1
  have atRight : roof.right ≤ right.val.spanRight := roofBounds.2.trans_eq hi
  apply visibleGapsHaveSpanPhase_of_edge_anchors checked
  · exact Or.inr ⟨left,covered_child_within_ceiling chain checked 0,⟨atLeft,leftInside.1⟩,phase 0,
      child_side_phase_at_boundary checked left false ⟨atLeft,leftInside.1,leftInside.2.le⟩ ((phase 0).spanSidesOpposite checked)⟩
  · exact Or.inr ⟨right,covered_child_within_ceiling chain checked (Fin.last m),⟨rightInside.2,atRight⟩,
      phase (Fin.last m),
      child_side_phase_at_boundary checked right true ⟨rightInside.1.le,rightInside.2,atRight⟩ ((phase (Fin.last m)).spanSidesOpposite checked)⟩

/-- Only a covered lower gap with one child, internal rays and no
anchored edge still requires a phase proof. -/
def RemainingLowerVisiblePhases (word : List Junction) : Prop :=
  ∀ (x : WordPoint word → Nat) (height : RunIndex word → Nat)
    (order : WordDrawingOrder x height) (injective : Function.Injective height),
    check (drawWord x height) = true → ∀ g : Gap word,
      ¬ (gapSegment order injective g).IsTop →
      (raysWithin order injective (gapSegment order injective g)).Nonempty →
      GapCovered x height g → CoveredCeilingChain order injective g 0 →
      (∀ b, ¬ GapEdgeHasAnchor order injective g b) →
      (∀ child : LowerComponent (gapSegment order injective g),
        child.val.ofBelowHeight.Within (gapSegment order injective g) →
          child.val.ofBelowHeight.VisibleGapsHaveSpanPhase order injective) →
      (gapSegment order injective g).VisibleGapsHaveSpanPhase order injective

/-- Induction over component height reduces visible phases to the
lower ceilings without sufficient edge anchors. -/
theorem visibleGapsHaveSpanPhase_of_remaining_lower
    {word : List Junction} (remaining : RemainingLowerVisiblePhases word)
    {x : WordPoint word → Nat} {height : RunIndex word → Nat}
    (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (checked : check (drawWord x height) = true) (g : Gap word) :
    (gapSegment order injective g).VisibleGapsHaveSpanPhase order injective := by
  classical
  let seg := gapSegment order injective
  induction g using (measure (fun p : Gap word => (seg p).height)).wf.induction with
  | h g ih =>
    have phase (child : LowerComponent (seg g)) (_ : child.val.ofBelowHeight.Within (seg g)) :
        child.val.ofBelowHeight.VisibleGapsHaveSpanPhase order injective := by
      obtain ⟨p, read⟩ := (gapSegment_bijective order injective).2 child.val.ofBelowHeight
      have low : (seg p).height < (seg g).height := by
        rw [show seg p = _ from read]
        exact (mem_belowHeight.mp child.val.runMem).2
      exact read ▸ ih p low
    by_cases withRays : (raysWithin order injective (seg g)).Nonempty
    swap
    · exact visibleGapsHaveSpanPhase_of_no_internal_rays order injective checked _
        (Finset.not_nonempty_iff_eq_empty.mp withRays)
    by_cases top : (seg g).IsTop
    · exact visibleGapsHaveSpanPhase_of_top checked top phase
    by_cases covered : GapCovered x height g
    swap
    · exact visibleGapsHaveSpanPhase_of_uncovered checked covered phase
    have stations : ∀ {s t}, IsStation word s → x s = x t → s = t :=
      drawWord_stations_separate_of_check order checked
    obtain ⟨m,⟨chain⟩⟩ := exists_covered_ceiling_chain order injective stations checked covered
    have childPhase t := phase _ (covered_child_within_ceiling chain checked t)
    by_cases contacts : 0 < m
    · exact chain.visibleGapsHaveSpanPhase_of_contacts checked covered contacts childPhase
    by_cases hasAnchor : ∃ b, GapEdgeHasAnchor order injective g b
    · obtain ⟨b,anchor⟩ := hasAnchor
      exact chain.visibleGapsHaveSpanPhase_of_one_edge checked covered childPhase
        (anchor.spanEdgeAnchor checked phase)
    have zero : m = 0 := by omega
    exact remaining x height order injective checked g top withRays covered (zero ▸ chain)
      (fun b anchor => hasAnchor ⟨b,anchor⟩) phase

theorem checkedSpanSides_of_remaining_lower_visible_phases {word : List Junction}
    (remaining : RemainingLowerVisiblePhases word) : CheckedSpanSides word := by
  intro x height order injective checked g _
  exact (visibleGapsHaveSpanPhase_of_remaining_lower remaining order injective checked g).spanSidesOpposite checked

/-- Ray-ended words with no immediate east-west valley have opposite
span sides at every maximal gap. -/
theorem checkedSpanSides_of_ray_endpoints_no_east_west
    {word : List Junction} (head : word.head?.any Junction.switchWalls = true)
    (tail : word.getLast?.any Junction.switchWalls = true)
    (noEW : ¬ [Junction.east, Junction.west] <:+: word) :
    CheckedSpanSides word := by
  apply checkedSpanSides_of_remaining_lower_visible_phases
  intro x height order injective checked g _ _ _ _ absent _
  obtain ⟨b, anchor⟩ := exists_gap_edge_anchor_of_no_east_west (order := order) (injective := injective)
    checked g head tail noEW
  exact (absent b anchor).elim

theorem checkedSpanSides_of_uncovered_lower_visible_phases
    {word : List Junction} (head : word.head?.any Junction.switchWalls = true)
    (tail : word.getLast?.any Junction.switchWalls = true)
    (noEW : ¬ [Junction.east, Junction.west] <:+: word)
    (_remaining : ∀ (x : WordPoint word → Nat) (height : RunIndex word → Nat)
      (order : WordDrawingOrder x height) (injective : Function.Injective height),
      check (drawWord x height) = true → ∀ g : Gap word,
        ¬ (gapSegment order injective g).IsTop → ¬ GapCovered x height g →
        (raysWithin order injective (gapSegment order injective g)).Nonempty →
        ¬ (∀ b, GapEdgeHasAnchor order injective g b) →
        (∀ child : LowerComponent (gapSegment order injective g),
          child.val.ofBelowHeight.Within (gapSegment order injective g) →
            child.val.ofBelowHeight.VisibleGapsHaveSpanPhase order injective) →
        (gapSegment order injective g).VisibleGapsHaveSpanPhase order injective) :
    CheckedSpanSides word :=
  checkedSpanSides_of_ray_endpoints_no_east_west head tail noEW

set_option maxHeartbeats 1000000 in
/-- A known span parity can supply the phase at a missing edge
when the other edge is anchored. -/
theorem visibleGapsHaveSpanPhase_of_span_and_one_anchor
    {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
    {order : WordDrawingOrder x height} {injective : Function.Injective height}
    (checked : check (drawWord x height) = true) {g : Gap word} {b : Bool}
    (anchor : SpanEdgeAnchor order injective g b)
    (span : (gapSegment order injective g).SpanSidesOpposite)
    (phase : ∀ child : LowerComponent (gapSegment order injective g),
      child.val.ofBelowHeight.Within (gapSegment order injective g) →
        child.val.ofBelowHeight.VisibleGapsHaveSpanPhase order injective) :
    (gapSegment order injective g).VisibleGapsHaveSpanPhase order injective := by
  let seg := gapSegment order injective
  let roof := seg g
  have stations : ∀ {s t}, IsStation word s → x s = x t → s = t :=
    drawWord_stations_separate_of_check order checked
  obtain ⟨edge,_,atLeft⟩ := roof.spanLeft_attained
  obtain ⟨p,rfl⟩ := (gapSegment_bijective order injective).2 edge
  have atRoofLeft : x (gapLeft word p) = roof.spanLeft := atLeft
  obtain ⟨r,atRoofRight⟩ := span_right_word_point order injective roof
  have outerDiff := span (gapLeft word p) r atRoofLeft atRoofRight
  have rightPhase : (r.val + 1) % 2 = rightEndParity word g := by
    rcases anchor with aligned | ⟨child,inside,reaches,childPhase,atSpan⟩
    · cases b
      · have same := RayStationStack.coincident_point_parity order injective stations checked
          (atRoofRight.trans aligned)
        cases dir : goingRight word g.val <;> simp [gapRight, rightEndParity, dir] at same ⊢ <;> omega
      · have same := RayStationStack.coincident_point_parity order injective stations checked
          (atRoofLeft.trans aligned)
        have point : (gapLeft word g).val % 2 = rightEndParity word g := by
          cases dir : goingRight word g.val <;> simp [gapLeft, rightEndParity, dir]
        have color := same.trans point
        omega
    · cases b
      · exact atSpan r (atRoofRight.trans ((span_edges_of_reaching_child checked child inside).2 reaches))
      · obtain ⟨q,right⟩ := span_right_word_point order injective child.val.ofBelowHeight
        have aligned := (span_edges_of_reaching_child checked child inside).1 reaches
        have atChild := atRoofLeft.trans (aligned.trans (spans_ofBelowHeight _).1.symm)
        have diff := childPhase.spanSidesOpposite checked (gapLeft word p) q atChild right
        have across := atSpan q (right.trans (spans_ofBelowHeight _).2)
        omega
  have leftPhase : (gapLeft word p).val % 2 = rightEndParity word g := by omega
  have inside (child : LowerComponent roof) {q : Segment (drawWord x height)}
      (own : q.Within child.val.ofBelowHeight) (within : q.Within roof) :
      child.val.ofBelowHeight.Within roof := by
    rcases own.containers_chain within with yes | above
    · exact yes
    · exact ((mem_belowHeight.mp child.val.runMem).2.not_ge above.height_le).elim
  have left : SpanEdgeAnchor order injective g true := by
    by_cases aligned : roof.spanLeft = roof.left
    · exact Or.inl aligned
    have low : roof.spanLeft < roof.left :=
      lt_of_le_of_ne (span_bounds (Within.refl roof)).1 aligned
    obtain ⟨q,within,atLeft⟩ := roof.spanLeft_attained
    have ne : q ≠ roof := fun eq => aligned (eq ▸ atLeft.symm)
    obtain ⟨child,own,meet⟩ := Segment.exists_lower_component_of_within checked within ne
    have bounds := span_bounds own
    have reaches : child.val.spanLeft ≤ roof.left ∧ roof.left < child.val.spanRight :=
      ⟨((spans_ofBelowHeight _).1.symm.trans_le bounds.1).trans (atLeft.trans_le low.le),meet.2⟩
    have contained := inside child own within
    have childPhase := phase child contained
    refine Or.inr ⟨child,contained,reaches,childPhase,?_⟩
    intro s right
    have edge := (span_edges_of_reaching_child checked child contained).1 reaches
    have diff := childPhase.spanSidesOpposite checked (gapLeft word p) s
      (atRoofLeft.trans (edge.trans (spans_ofBelowHeight _).1.symm))
      (right.trans (spans_ofBelowHeight _).2.symm)
    omega
  have right : SpanEdgeAnchor order injective g false := by
    by_cases aligned : roof.spanRight = roof.right
    · exact Or.inl aligned
    have high : roof.right < roof.spanRight :=
      lt_of_le_of_ne (span_bounds (Within.refl roof)).2 (fun eq => aligned eq.symm)
    obtain ⟨q,within,atRight⟩ := roof.spanRight_attained
    have ne : q ≠ roof := fun eq => aligned (eq ▸ atRight.symm)
    obtain ⟨child,own,meet⟩ := Segment.exists_lower_component_of_within checked within ne
    have bounds := span_bounds own
    have reaches : child.val.spanLeft < roof.right ∧ roof.right ≤ child.val.spanRight :=
      ⟨meet.1, (high.le.trans_eq atRight.symm).trans (bounds.2.trans_eq (spans_ofBelowHeight _).2)⟩
    have contained := inside child own within
    refine Or.inr ⟨child,contained,reaches,phase child contained,?_⟩
    intro s edge
    have atRoof := (span_edges_of_reaching_child checked child contained).2 reaches
    have same := RayStationStack.coincident_point_parity order injective stations checked
      (edge.trans (atRoof.symm.trans atRoofRight.symm))
    omega
  exact visibleGapsHaveSpanPhase_of_edge_anchors checked left right

open scoped BigOperators in
/-- A covered ceiling with known span parity determines any one missing
child parity, including an end child. -/
theorem _root_.MapFolding.RayFaceAccounting.CoveredCeilingChain.spanSidesOpposite_of_other_children
    {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
    {order : WordDrawingOrder x height} {injective : Function.Injective height}
    {g : Gap word} {m : Nat} (chain : CoveredCeilingChain order injective g m)
    (checked : check (drawWord x height) = true) (covered : GapCovered x height g)
    (span : (gapSegment order injective g).SpanSidesOpposite)
    (t : Fin (m + 1))
    (others : ∀ u, u ≠ t → (chain.component u).val.val.ofBelowHeight.SpanSidesOpposite) :
    (chain.component t).val.val.ofBelowHeight.SpanSidesOpposite := by
  classical
  let child (k : Fin (m + 1)) := (chain.component k).val.val.ofBelowHeight
  obtain ⟨edge,_,atLeft⟩ := (child 0).spanLeft_attained
  obtain ⟨p,rfl⟩ := (gapSegment_bijective order injective).2 edge
  let right (i : Fin (m + 1)) := (span_right_word_point order injective (child i)).choose
  have right_at (i : Fin (m + 1)) : x (right i) = (child i).spanRight :=
    (span_right_word_point order injective (child i)).choose_spec
  let point : Fin (m + 2) → WordPoint word := Fin.cases (gapLeft word p) right
  have atRight (i : Fin (m + 1)) : x (point i.succ) = (child i).spanRight := right_at i
  have left_at (i : Fin (m + 1)) : x (point i.castSucc) = (child i).spanLeft := by
    induction i using Fin.cases with
    | zero => exact atLeft
    | succ k =>
      have next : k.succ.castSucc = k.castSucc.succ := Fin.ext rfl
      rw [next,atRight]
      exact ((spans_ofBelowHeight _).2.trans (chain.leftEnd k)).trans
        ((spans_ofBelowHeight _).1.trans (chain.rightStart k)).symm
  let bit (i : Fin (m + 2)) : ZMod 2 := (point i).val
  have one_of_different {a b : WordPoint word} (ne : a.val % 2 ≠ b.val % 2) :
      (b.val : ZMod 2) - (a.val : ZMod 2) = 1 := by
    have diff : (b.val : ZMod 2) - (a.val : ZMod 2) ≠ 0 := by
      intro zero
      exact ne.symm ((ZMod.natCast_eq_natCast_iff' _ _ 2).mp (sub_eq_zero.mp zero))
    generalize ((b.val : ZMod 2) - (a.val : ZMod 2)) = c at diff ⊢
    fin_cases c
    · exact (diff rfl).elim
    · rfl
  obtain ⟨left,rightEnd⟩ := chain.span_eq_child_ends checked covered
  have whole : bit (Fin.last (m + 1)) - bit 0 = 1 := by
    have l := (left_at 0).trans ((spans_ofBelowHeight _).1.trans left.symm)
    have r := (atRight (Fin.last m)).trans ((spans_ofBelowHeight _).2.trans rightEnd.symm)
    exact one_of_different (span _ _ l r)
  let δ (i : Fin (m + 1)) := bit i.succ - bit i.castSucc
  have known (i : Fin (m + 1)) (ne : i ≠ t) : δ i = 1 :=
    one_of_different (others _ ne _ _ (left_at i) (atRight i))
  have rest : ∑ i ∈ Finset.univ.erase t, δ i = 0 := by
    rw [Finset.sum_congr rfl (fun i hi => known i (Finset.ne_of_mem_erase hi)),Finset.sum_const, nsmul_eq_mul]
    simpa using (Nat.even_iff.mpr (chain.even_contacts checked covered)).natCast_zmod_two
  have sum : ∑ i, δ i = 1 := (sum_point_differences bit).trans whole
  have unknown := Finset.sum_erase_add (s := Finset.univ) (f := δ) (Finset.mem_univ t)
  rw [rest,sum,zero_add] at unknown
  intro l r hl hr same
  have stations : ∀ {a b}, IsStation word a → x a = x b → a = b :=
    drawWord_stations_separate_of_check order checked
  have leftParity := RayStationStack.coincident_point_parity order injective stations checked
    (hl.trans (left_at t).symm)
  have rightParity := RayStationStack.coincident_point_parity order injective stations checked
    (hr.trans (atRight t).symm)
  have equal : bit t.succ = bit t.castSucc := by
    apply (ZMod.natCast_eq_natCast_iff' _ _ 2).mpr
    omega
  exact (one_ne_zero : (1 : ZMod 2) ≠ 0) (unknown.symm.trans (sub_eq_zero.mpr equal))

/-- A missing interior child is a special case of reconstructing a
child's parity from its siblings and a covered ceiling. -/
theorem _root_.MapFolding.RayFaceAccounting.CoveredCeilingChain.spanSidesOpposite_of_one_missing_child
    {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
    {order : WordDrawingOrder x height} {injective : Function.Injective height}
    {g : Gap word} {m : Nat} (chain : CoveredCeilingChain order injective g m)
    (checked : check (drawWord x height) = true) (covered : GapCovered x height g)
    (span : (gapSegment order injective g).SpanSidesOpposite)
    {t : Fin (m + 1)} (_after : 0 < t.val) (_before : t.val < m)
    (others : ∀ u, u ≠ t → (chain.component u).val.val.ofBelowHeight.SpanSidesOpposite) :
    (chain.component t).val.val.ofBelowHeight.SpanSidesOpposite :=
  chain.spanSidesOpposite_of_other_children checked covered span t others

/-- A spanning gap or an anchored covered ceiling with certified
lower components supplies a phase for the upper boundary. -/
inductive SpanPhaseCertificate
    {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
    (order : WordDrawingOrder x height) (injective : Function.Injective height) :
    Segment (drawWord x height) → Prop
  | noInternalRays (root : Segment (drawWord x height))
      (empty : raysWithin order injective root = ∅) :
      SpanPhaseCertificate order injective root
  | spanning (g : Gap word)
      (left : (gapSegment order injective g).spanLeft = x (gapLeft word g))
      (right : (gapSegment order injective g).spanRight = x (gapRight word g)) :
      SpanPhaseCertificate order injective (gapSegment order injective g)
  | coveredTurn {g : Gap word} {m : Nat} (chain : CoveredCeilingChain order injective g m)
      (covered : GapCovered x height g) {j : Fin word.length}
      (turn : (word.get j).switchWalls = false) (incident : IncidentCut chain.lowerColumns g j)
      (children : ∀ t, SpanPhaseCertificate order injective (chain.component t).val.val.ofBelowHeight) :
      SpanPhaseCertificate order injective (gapSegment order injective g)
  | coveredEdge {g : Gap word} {m : Nat} (chain : CoveredCeilingChain order injective g m)
      (covered : GapCovered x height g)
      (aligned : (gapSegment order injective g).spanLeft = x (gapLeft word g) ∨
        (gapSegment order injective g).spanRight = x (gapRight word g))
      (children : ∀ t, SpanPhaseCertificate order injective (chain.component t).val.val.ofBelowHeight) :
      SpanPhaseCertificate order injective (gapSegment order injective g)

  | anchoredEdges (g : Gap word) (anchors : ∀ b, GapEdgeHasAnchor order injective g b)
      (children : ∀ child : LowerComponent (gapSegment order injective g),
        child.val.ofBelowHeight.Within (gapSegment order injective g) →
          SpanPhaseCertificate order injective child.val.ofBelowHeight) :
      SpanPhaseCertificate order injective (gapSegment order injective g)
  | spanAndAnchor (g : Gap word) (b : Bool) (anchor : GapEdgeHasAnchor order injective g b)
      (span : (gapSegment order injective g).SpanSidesOpposite)
      (children : ∀ child : LowerComponent (gapSegment order injective g),
        child.val.ofBelowHeight.Within (gapSegment order injective g) →
          SpanPhaseCertificate order injective child.val.ofBelowHeight) :
      SpanPhaseCertificate order injective (gapSegment order injective g)


theorem SpanPhaseCertificate.visibleGapsHaveSpanPhase
    {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
    {order : WordDrawingOrder x height} {injective : Function.Injective height}
    {root : Segment (drawWord x height)} (cert : SpanPhaseCertificate order injective root)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true) :
    root.VisibleGapsHaveSpanPhase order injective := by
  induction cert with
  | noInternalRays root empty =>
    exact visibleGapsHaveSpanPhase_of_no_internal_rays order injective checked root empty
  | spanning _ left right => exact Segment.visibleGapsHaveSpanPhase_of_endpoint_span checked left right
  | coveredTurn chain covered turn incident _ ih =>
    exact chain.visibleGapsHaveSpanPhase_of_turn_port stations checked covered turn incident ih
  | coveredEdge chain covered aligned _ ih =>
    exact chain.visibleGapsHaveSpanPhase_of_aligned_edge stations checked covered ih aligned
  | anchoredEdges _ anchors _ ih =>
    exact visibleGapsHaveSpanPhase_of_edge_anchors checked
      ((anchors true).spanEdgeAnchor checked ih) ((anchors false).spanEdgeAnchor checked ih)
  | spanAndAnchor _ _ anchor span _ ih =>
    exact visibleGapsHaveSpanPhase_of_span_and_one_anchor checked (anchor.spanEdgeAnchor checked ih) span ih

/-- A final turn can use the attaching child's visible phase even
when the incident gap lies below the child root. -/
structure UncoveredFinalTurnWithChild {word : List Junction} {x : WordPoint word → Nat}
    {height : RunIndex word → Nat} (order : WordDrawingOrder x height)
    (injective : Function.Injective height) where
  cut : CeilingCut x (Fin.last word.length)
  turn : Fin word.length
  last : turn.succ = Fin.last word.length
  noRay : (word.get turn).switchWalls = false
  child : LowerComponent (gapSegment order injective (Fin.last word.length))
  inside : child.val.ofBelowHeight.Within (gapSegment order injective (Fin.last word.length))
  attaches : (gapSegment order injective turn.castSucc).Within child.val.ofBelowHeight

/-- An uncovered final turn may inherit a visible phase from a
certificate for its attaching child. -/
structure FinalTurnWithChildPhase {word : List Junction} {x : WordPoint word → Nat}
    {height : RunIndex word → Nat} (order : WordDrawingOrder x height)
    (injective : Function.Injective height) extends UncoveredFinalTurnWithChild order injective where
  phase : SpanPhaseCertificate order injective child.val.ofBelowHeight

theorem FinalTurnWithChildPhase.spanSidesOpposite
    {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
    {order : WordDrawingOrder x height} {injective : Function.Injective height}
    (shape : FinalTurnWithChildPhase order injective)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true) :
    (gapSegment order injective (Fin.last word.length)).SpanSidesOpposite := by
  obtain ⟨⟨cut,j,last,turn,child,inside,attaches⟩,cert⟩ := shape
  let root := child.val.ofBelowHeight
  have phase := cert.visibleGapsHaveSpanPhase stations checked
  have lower : root.height < height (gapRun word j.succ) := by
    have below := (mem_belowHeight.mp child.val.runMem).2
    change root.height < (gapSegment order injective (Fin.last word.length)).height at below
    rw [← last] at below
    simpa only [Segment.height, gapSegment_height] using below
  have orient (s : WordPoint word) (edge : x s = root.spanRight) :
      (s.val + 1) % 2 = rightEndParity word (Fin.last word.length) := by
    rw [← last]
    exact Segment.span_phase_at_turn stations checked turn (Or.inl ⟨rfl, rfl⟩) lower attaches phase edge
  apply cut.spanSidesOpposite_of_final_turn order injective stations checked last turn child inside attaches
  intro p atP
  have index : j.val + 1 = word.length := congrArg Fin.val last
  change p.val % 2 = (j.val + 1) % 2
  cases dir : goingRight word word.length
  · have right : x p = root.spanRight := by
      simpa only [dir, Bool.false_eq_true, ite_false, root, spans_ofBelowHeight] using atP
    have side := orient p right
    simp [rightEndParity, dir] at side
    omega
  · have left : x p = root.spanLeft := by
      simpa only [dir, ite_true, root, spans_ofBelowHeight] using atP
    obtain ⟨s,right⟩ := span_right_word_point order injective root
    have side := orient s right
    have distinct := phase.spanSidesOpposite checked p s left right
    simp [rightEndParity, dir] at side
    omega

/-- An uncovered initial turn can use a certified attaching child
without requiring its incident gap to be the child's root. -/
structure InitialTurnWithChildPhase {word : List Junction} {x : WordPoint word → Nat}
    {height : RunIndex word → Nat} (order : WordDrawingOrder x height)
    (injective : Function.Injective height) where
  cut : CeilingCut x (0 : Gap word)
  turn : Fin word.length
  first : turn.castSucc = 0
  noRay : (word.get turn).switchWalls = false
  child : LowerComponent (gapSegment order injective (0 : Gap word))
  inside : child.val.ofBelowHeight.Within (gapSegment order injective (0 : Gap word))
  attaches : (gapSegment order injective turn.succ).Within child.val.ofBelowHeight
  phase : SpanPhaseCertificate order injective child.val.ofBelowHeight

theorem InitialTurnWithChildPhase.spanSidesOpposite
    {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
    {order : WordDrawingOrder x height} {injective : Function.Injective height}
    (shape : InitialTurnWithChildPhase order injective)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true) :
    (gapSegment order injective (0 : Gap word)).SpanSidesOpposite := by
  obtain ⟨cut,j,first,turn,child,inside,attaches,cert⟩ := shape
  let g : Gap word := 0
  let roof := gapSegment order injective g
  have heading : goingRight word 0 = true := rfl
  have left := cut.span_edge_at_initial_endpoint order injective
  have turning : goingRight word j.succ.val = false := by
    have opposite := travel_reverses_at_turn turn
    change goingRight word j.succ.val = !goingRight word j.castSucc.val at opposite
    simpa [first, show goingRight word 0 = true from heading] using opposite
  have theTurn : gapRight word g = markerPoint j := by
    have index : j.val = 0 := congrArg Fin.val first
    apply Fin.ext
    simp [gapRight, heading, markerPoint, g, index]
  have lowerTurn : gapRight word j.succ = markerPoint j := by
    unfold gapRight
    rw [turning]
    rfl
  have width := order.gaps j.succ
  have bound := span_bounds attaches
  have meets : child.val.spanLeft < roof.right ∧ roof.right ≤ child.val.spanRight := by
    rw [(spans_ofBelowHeight child.val).1, (spans_ofBelowHeight child.val).2] at bound
    change child.val.spanLeft < x (gapRight word g) ∧ x (gapRight word g) ≤ child.val.spanRight
    rw [theTurn, ← lowerTurn]
    exact ⟨bound.1.trans_lt width, bound.2⟩
  have right := (span_edges_of_reaching_child checked child inside).2 meets
  have below : child.val.ofBelowHeight.height < height (gapRun word g) := by
    have low := (mem_belowHeight.mp child.val.runMem).2
    change child.val.ofBelowHeight.height < roof.height at low
    simpa only [roof, Segment.height, gapSegment_height] using low
  intro a b atA atB
  have lo := RayStationStack.coincident_point_parity order injective stations checked (atA.trans left)
  have hi := Segment.span_phase_at_turn stations checked turn (Or.inr ⟨rfl,first.symm⟩) below attaches
    (cert.visibleGapsHaveSpanPhase stations checked) (atB.trans (right.trans (spans_ofBelowHeight _).2.symm))
  have high : (b.val + 1) % 2 = 0 := by
    simpa only [rightEndParity, Fin.val_zero, heading, ite_true, Nat.zero_mod] using hi
  change a.val % 2 = 0 at lo
  omega

/-- The span parity cases left after the endpoint, empty-cut, turn-only
and straddling-component arguments. -/
def RemainingSpanSides (word : List Junction) : Prop :=
  ∀ (x : WordPoint word → Nat) (height : RunIndex word → Nat)
    (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (_stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (_checked : check (drawWord x height) = true) (g : Gap word),
    (gapSegment order injective g).IsTop →
    ¬ SpanPhaseCertificate order injective (gapSegment order injective g) →
    (∀ (first : Bool) (blocks : Blocks first x) (i : Fin (blocks.boundaries + 1)),
      (∀ a b : Gap word, blocks.index a = blocks.index b ↔
        topComponent _checked (gapSegment order injective a) = topComponent _checked (gapSegment order injective b)) →
      g ∈ blocks.columns i → ¬ (blocks.InternalTurns i ∨ blocks.WordEndsStraddle i ∨
        blocks.HasCoveredCeilingSpanCertificate i order injective g ∨
        (blocks.HasCoveredCeilingWithEndParities i order injective g ∧
          (WordEndsToOneSide x g ∨ (blocks.index (0 : Gap word) ≠ i ∧ blocks.index (Fin.last word.length) ≠ i))))) →
    (IsStation word (gapLeft word g) ∨ IsStation word (gapRight word g)) →
    (∀ pre r keep m, drawWord x height = pre ++ [r] → r.marks = keep ++ [m] → g ≠ Fin.last _) →
    (∀ pre r, drawWord x height = pre ++ [r] → pre ≠ [] → r.marks = [] →
      GapCovered x height g → g ≠ Fin.last word.length) →
    (g = Fin.last word.length → ¬ Nonempty (FinalTurnAfterRay order injective)) →
    (g = Fin.last word.length → ¬ Nonempty (FinalTurnAfterUnblockedRay x height)) →
    (g = Fin.last word.length → ¬ Nonempty (FinalTurnWithChildPhase order injective)) →
    (g = 0 → ¬ Nonempty (InitialTurnBeforeRay order injective)) →
    (g = 0 → ¬ Nonempty (InitialTurnBeforeUnblockedRay x height)) →
    (g = 0 → ¬ Nonempty (InitialTurnWithChildPhase order injective)) →
    (∀ head tail, drawWord x height = head :: tail →
      (GapCovered x height (0 : Gap word) ∨ head.marks ≠ []) → g ≠ 0) →
    (¬ GapCovered x height g → (g = 0 ∨ g = Fin.last word.length)) →
    (¬ GapCovered x height g → g = 0 →
      ∀ j : Fin word.length, j.castSucc = 0 → (word.get j).switchWalls = false) →
    (∀ s : List Junction, s.length < word.length → CheckedSpanSides s) →
    (gapSegment order injective g).SpanSidesOpposite

theorem checkedSpanSides_of_remaining_step
    {word : List Junction} (remaining : RemainingSpanSides word)
    (shorter : ∀ w : List Junction, w.length < word.length → CheckedSpanSides w) :
    CheckedSpanSides word := by
  intro x height order injective checked g maximal
  let roof := gapSegment order injective g
  have stations : ∀ {s t}, IsStation word s → x s = x t → s = t :=
    drawWord_stations_separate_of_check order checked
  by_cases anchored : SpanPhaseCertificate order injective roof
  · exact (anchored.visibleGapsHaveSpanPhase stations checked).spanSidesOpposite checked
  by_cases blockCase : ∃ (first : Bool) (blocks : Blocks first x) (i : Fin (blocks.boundaries + 1)),
      (∀ a b : Gap word, blocks.index a = blocks.index b ↔
        topComponent checked (gapSegment order injective a) = topComponent checked (gapSegment order injective b)) ∧
      g ∈ blocks.columns i ∧ (blocks.InternalTurns i ∨ blocks.WordEndsStraddle i ∨
        blocks.HasCoveredCeilingSpanCertificate i order injective g ∨
        (blocks.HasCoveredCeilingWithEndParities i order injective g ∧
          (WordEndsToOneSide x g ∨ (blocks.index (0 : Gap word) ≠ i ∧ blocks.index (Fin.last word.length) ≠ i))))
  · obtain ⟨first,blocks,i,top,gm,reason⟩ := blockCase
    rcases reason with turns | straddles | certificate | ⟨shape,ends⟩
    · have visible := Blocks.visibleGapsHaveSpanPhase_of_internal_turns stations checked top gm maximal turns
      exact visible.spanSidesOpposite checked
    · exact blocks.spanSidesOpposite_of_straddling_word_ends stations checked top gm maximal straddles
    · exact Blocks.HasCoveredCeilingSpanCertificate.spanSidesOpposite blocks certificate stations checked
    · exact blocks.spanSidesOpposite_of_covered_ceiling_end_parities stations checked top gm maximal shape ends
  have remainingBlock first (blocks : Blocks first x) i
      (top : ∀ a b : Gap word, blocks.index a = blocks.index b ↔
        topComponent checked (gapSegment order injective a) = topComponent checked (gapSegment order injective b))
      (gm : g ∈ blocks.columns i) :
      ¬ (blocks.InternalTurns i ∨ blocks.WordEndsStraddle i ∨
        blocks.HasCoveredCeilingSpanCertificate i order injective g ∨
        (blocks.HasCoveredCeilingWithEndParities i order injective g ∧
          (WordEndsToOneSide x g ∨ (blocks.index (0 : Gap word) ≠ i ∧ blocks.index (Fin.last word.length) ≠ i)))) :=
    fun reason => blockCase ⟨first,blocks,i,top,gm,reason⟩
  by_cases station : IsStation word (gapLeft word g) ∨ IsStation word (gapRight word g)
  swap
  · have lStation : ¬ IsStation word (gapLeft word g) := fun h => station (Or.inl h)
    have rStation : ¬ IsStation word (gapRight word g) := fun h => station (Or.inr h)
    obtain ⟨j,left,jRay⟩ := RayParity.exists_ray_of_not_station lStation
    obtain ⟨k,right,kRay⟩ := RayParity.exists_ray_of_not_station rStation
    have jEnd : markerPoint j = g.castSucc ∨ markerPoint j = g.succ := by
      cases travel : goingRight word g.val
      · exact Or.inr (by simpa [gapLeft,travel] using left)
      · exact Or.inl (by simpa [gapLeft,travel] using left)
    have kEnd : markerPoint k = g.castSucc ∨ markerPoint k = g.succ := by
      cases travel : goingRight word g.val
      · exact Or.inl (by simpa [gapRight,travel] using right)
      · exact Or.inr (by simpa [gapRight,travel] using right)
    exact Segment.spanSidesOpposite_of_ray_endpoints stations checked jRay kRay
      (height_eq_of_endpoint_marker jRay jEnd).le (height_eq_of_endpoint_marker kRay kEnd).le
      (congrArg x left.symm) (congrArg x right.symm)
  by_cases final : ∃ pre r keep m, drawWord x height = pre ++ [r] ∧ r.marks = keep ++ [m] ∧
      g = Fin.last word.length
  · obtain ⟨pre,r,keep,m,drawn,marks,rfl⟩ := final
    have read := (word_drawWord_of_order order).symm.trans (congrArg RayDiagram.word drawn)
    subst word
    obtain ⟨blocks,top⟩ := exists_blocks false order injective stations checked
    let i := blocks.index (Fin.last (RayDiagram.word (pre ++ [r])).length)
    have gm : Fin.last _ ∈ blocks.columns i := blocks.mem_columns.mpr rfl
    have highest {p : Gap (RayDiagram.word (pre ++ [r]))} (pm : p ∈ blocks.columns i) (ne : p ≠ Fin.last _) :
        height (gapRun _ p) < height (gapRun _ (Fin.last _)) := by
      have same := (top p (Fin.last _)).mp (blocks.mem_columns.mp pm).symm
      have inside := within_topComponent checked (gapSegment order injective p)
      rw [same, ← maximal _ (within_topComponent checked _)] at inside
      have low := lt_of_le_of_ne inside.height_le
        (fun eq => ne (gapSegment_injective order injective (inside.eq_of_height_eq checked eq)))
      simpa only [Segment.height,gapSegment_height] using low
    exact blocks.spanSidesOpposite_of_marked_final_gap stations checked top drawn marks gm highest shorter
  have notMarked : ∀ pre r keep m, drawWord x height = pre ++ [r] → r.marks = keep ++ [m] →
      g ≠ Fin.last word.length := fun pre r keep m drawn marks atEnd => final ⟨pre,r,keep,m,drawn,marks,atEnd⟩
  by_cases finalTurn : ∃ pre r, drawWord x height = pre ++ [r] ∧ pre ≠ [] ∧ r.marks = [] ∧
      GapCovered x height g ∧ g = Fin.last word.length
  · obtain ⟨pre,r,drawn,nonempty,unmarked,covered,rfl⟩ := finalTurn
    have read := (word_drawWord_of_order order).symm.trans (congrArg RayDiagram.word drawn)
    subst word
    exact spanSidesOpposite_of_covered_unmarked_final stations checked drawn nonempty unmarked maximal covered shorter
  have notFinalTurn pre r (drawn : drawWord x height = pre ++ [r]) (nonempty : pre ≠ [])
      (unmarked : r.marks = []) (covered : GapCovered x height g) (eq : g = Fin.last word.length) : False :=
    finalTurn ⟨pre,r,drawn,nonempty,unmarked,covered,eq⟩

  by_cases rayAnchored : g = Fin.last word.length ∧ Nonempty (FinalTurnAfterRay order injective)
  · obtain ⟨rfl,⟨shape⟩⟩ := rayAnchored
    exact shape.spanSidesOpposite stations checked maximal shorter
  have notRayAnchored (atEnd : g = Fin.last word.length) (shape : Nonempty (FinalTurnAfterRay order injective)) :
      False := rayAnchored ⟨atEnd,shape⟩
  by_cases unblockedAnchor : g = Fin.last word.length ∧ Nonempty (FinalTurnAfterUnblockedRay x height)
  · obtain ⟨rfl,⟨shape⟩⟩ := unblockedAnchor
    exact shape.spanSidesOpposite stations checked maximal shorter
  have notUnblockedAnchor (atEnd : g = Fin.last word.length)
      (shape : Nonempty (FinalTurnAfterUnblockedRay x height)) : False := unblockedAnchor ⟨atEnd,shape⟩
  by_cases childAnchored : g = Fin.last word.length ∧ Nonempty (FinalTurnWithChildPhase order injective)
  · obtain ⟨rfl,⟨shape⟩⟩ := childAnchored
    exact shape.spanSidesOpposite stations checked
  have noChildAnchor (atEnd : g = Fin.last word.length)
      (shape : Nonempty (FinalTurnWithChildPhase order injective)) : False :=
    childAnchored ⟨atEnd,shape⟩
  by_cases initialRayAnchored : g = 0 ∧ Nonempty (InitialTurnBeforeRay order injective)
  · obtain ⟨rfl,⟨shape⟩⟩ := initialRayAnchored
    exact shape.spanSidesOpposite checked maximal shorter
  have notInitialRayAnchored (atStart : g = 0)
      (shape : Nonempty (InitialTurnBeforeRay order injective)) : False :=
    initialRayAnchored ⟨atStart,shape⟩
  by_cases initialUnblockedAnchor : g = 0 ∧ Nonempty (InitialTurnBeforeUnblockedRay x height)
  · obtain ⟨rfl,⟨shape⟩⟩ := initialUnblockedAnchor
    exact shape.spanSidesOpposite checked maximal shorter
  have notInitialUnblockedAnchor (atStart : g = 0)
      (shape : Nonempty (InitialTurnBeforeUnblockedRay x height)) : False := initialUnblockedAnchor ⟨atStart,shape⟩
  by_cases initialChildAnchored : g = 0 ∧ Nonempty (InitialTurnWithChildPhase order injective)
  · obtain ⟨rfl,⟨shape⟩⟩ := initialChildAnchored
    exact shape.spanSidesOpposite stations checked
  have noInitialChildAnchor (atStart : g = 0)
      (shape : Nonempty (InitialTurnWithChildPhase order injective)) : False :=
    initialChildAnchored ⟨atStart,shape⟩
  by_cases initialCoveredOrMarked : ∃ head tail, drawWord x height = head :: tail ∧
      (GapCovered x height (0 : Gap word) ∨ head.marks ≠ []) ∧ g = 0
  · obtain ⟨head,tail,drawn,initial,rfl⟩ := initialCoveredOrMarked
    exact spanSidesOpposite_of_initial_covered_or_marked order injective checked drawn maximal initial shorter
  have notInitialCoveredOrMarked head tail (drawn : drawWord x height = head :: tail)
      (initial : GapCovered x height (0 : Gap word) ∨ head.marks ≠ []) (atStart : g = 0) : False :=
    initialCoveredOrMarked ⟨head,tail,drawn,initial,atStart⟩
  by_cases endGap : g = 0 ∨ g = Fin.last word.length
  swap
  · by_cases covered : GapCovered x height g
    · exact remaining x height order injective stations checked g maximal anchored remainingBlock station notMarked notFinalTurn notRayAnchored notUnblockedAnchor noChildAnchor notInitialRayAnchored notInitialUnblockedAnchor noInitialChildAnchor
        notInitialCoveredOrMarked
        (fun uncovered => (uncovered covered).elim) (fun uncovered => (uncovered covered).elim) shorter
    · exact spanSidesOpposite_of_uncovered_nonterminal order injective stations checked maximal
        covered (fun eq => endGap (Or.inl eq)) (fun eq => endGap (Or.inr eq)) shorter
  by_cases initial : ∃ j : Fin word.length, j.castSucc = 0 ∧ (word.get j).switchWalls = true ∧
      g = 0 ∧ ¬ GapCovered x height g
  · obtain ⟨j,jZero,jRay,rfl,uncovered⟩ := initial
    obtain ⟨blocks,top⟩ := exists_blocks false order injective stations checked
    let i := blocks.index (0 : Gap word)
    have gm : (0 : Gap word) ∈ blocks.columns i := blocks.mem_columns.mpr rfl
    have highest (p : Gap word) (pm : p ∈ blocks.columns i) (ne : p ≠ 0) :
        height (gapRun word p) < height (gapRun word (0 : Gap word)) := by
      have same := (top p (0 : Gap word)).mp (blocks.mem_columns.mp pm).symm
      have inside := within_topComponent checked (gapSegment order injective p)
      rw [same, ← maximal _ (within_topComponent checked _)] at inside
      have low := lt_of_le_of_ne inside.height_le
        (fun eq => ne (gapSegment_injective order injective (inside.eq_of_height_eq checked eq)))
      simpa only [Segment.height,gapSegment_height] using low
    obtain ⟨cut⟩ := blocks.exists_ceiling_cut_of_uncovered order gm uncovered highest
    exact cut.spanSidesOpposite_of_initial_ray order injective stations checked jZero jRay
  exact remaining x height order injective stations checked g maximal anchored remainingBlock station notMarked notFinalTurn notRayAnchored notUnblockedAnchor noChildAnchor notInitialRayAnchored notInitialUnblockedAnchor noInitialChildAnchor
    notInitialCoveredOrMarked (fun _ => endGap) (fun openGap zero j start => Bool.eq_false_iff.mpr
      (fun ray => initial ⟨j,start,ray,zero,openGap⟩)) shorter

theorem checkedSpanSides_iff_remaining :
    (∀ word, CheckedSpanSides word) ↔ ∀ word, RemainingSpanSides word := by
  constructor
  · intro all word x height order injective _ checked g maximal
    intros
    exact all word x height order injective checked g maximal
  · intro remaining word
    induction word using (measure (fun w : List Junction => w.length)).wf.induction with
    | h word ih => exact checkedSpanSides_of_remaining_step (remaining word) ih

/-- For a covered maximal final gap, orders and span parities for
shorter words give both induction properties for this component. -/
theorem Blocks.hasCheckedComponentOrder_of_covered_terminal_ray_of_smaller_span_parities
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
    (smaller : ∀ short : List Junction, short.length < (RayDiagram.word (pre ++ [r])).length →
      CheckedComponentOrders short)
    (smallerParity : ∀ short : List Junction, short.length < (RayDiagram.word (pre ++ [r])).length →
      CheckedSpanSides short) :
    blocks.HasCheckedComponentOrder order injective i ∧ (gapSegment order injective (Fin.last _)).SpanSidesOpposite := by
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
  have parity := chain.child_span_parity_of_top_final_ray stations checked drawn whole marks maximal smallerParity
  exact ⟨blocks.hasCheckedComponentOrder_of_covered_terminal_ray_with_span_parity stations checked top
    drawn marks chain columns covered parity smaller, chain.spanSidesOpposite_of_children checked covered parity⟩

/-- Reassemble a covered terminal gap whose lower exterior
ports enter from the left. The clipped prefix supplies the child
orders, including comparisons at contacts on the same folded side. -/
theorem Blocks.hasCheckedComponentOrder_of_covered_terminal_ray_with_left_ports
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
    (noLowerExit : ∀ {j : Fin (RayDiagram.word (pre ++ [r])).length},
      blocks.index j.castSucc ≠ blocks.index j.succ → leftTunnelColumn _ j ∉ chain.lowerColumns)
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
  obtain ⟨children, facing⟩ := chain.exists_facing_child_orders_of_top_final_ray
    stations checked drawn whole marks maximal smaller
  let sections := chain.sections first stations checked
  let ports : Set (Fin long.length) := {j | blocks.index j.castSucc ≠ blocks.index j.succ ∧
    blocks.index (rightTunnelColumn long j) = i ∧ rightTunnelColumn long j ≠ ceiling}
  have atStart (j : Fin long.length) (requested : j ∈ ports) :
      rightTunnelColumn long j ∈ sections.part 0 ∧ ¬ RetainedCut (sections.part 0) j := by
    obtain ⟨cross, enters, different⟩ := requested
    have member := blocks.mem_columns.mpr enters.symm
    have low := (Finset.mem_insert.mp (columns ▸ member)).resolve_left different
    let child := sections.index (rightTunnelColumn long j)
    have owned : chain.Owns child (rightTunnelColumn long j) :=
      (chain.mem_sections_part (first := first) stations checked).mp (sections.mem_part.mpr ⟨low,rfl⟩)
    obtain ⟨ray, _, t, left, right, _⟩ := blocks.atBoundary j cross
    obtain ⟨lastLeft, firstRight⟩ := adjacent_ray_gaps j ray
    have before : blocks.index (leftTunnelColumn long j) < blocks.index ceiling := by
      rw [← (blocks.mem_columns.mp gm), ← enters, left, right]
      exact Nat.lt_succ_self _
    have reaches : x (gapLeft long (rightTunnelColumn long j)) ≤ x (gapLeft long ceiling) := by
      rw [firstRight, ← lastLeft]
      exact blocks.geometricOrder before
    have atFirst := (chain.owner_at_ceiling_end checked owned).1 reaches
    refine ⟨sections.mem_part.mpr ⟨low,atFirst⟩, ?_⟩
    intro both
    have leftMem : j.castSucc ∈ blocks.columns i :=
      columns.symm ▸ Finset.mem_insert_of_mem (sections.mem_part.mp both.1).1
    have rightMem : j.succ ∈ blocks.columns i :=
      columns.symm ▸ Finset.mem_insert_of_mem (sections.mem_part.mp both.2).1
    exact cross ((blocks.mem_columns.mp leftMem).symm.trans (blocks.mem_columns.mp rightMem))
  obtain ⟨walls, nesting, enclosed, free⟩ := chain.exists_outermost_order_with_left_ports stations checked
    children facing (no_lower_cut_at_final_ray (pre := pre) marks height chain.lowerColumns lower)
    ports atStart
  let castWalls : PartialWallOrder first long.get (blocks.columns i) := columns.symm ▸ walls
  have coords : castWalls.coord = walls.coord := by
    generalize blocks.columns i = cols at columns castWalls
    subst cols
    rfl
  have exposedCast (side : Nat) (p : Wall long.length) :
      castWalls.Exposed side p ↔ walls.Exposed side p := by
    generalize blocks.columns i = cols at columns castWalls
    subst cols
    rfl
  have encloses (p : Gap long) (pm : p ∈ blocks.columns i) (ne : p ≠ ceiling) :
      InsideTunnel (coordinateInterval castWalls.coord p) (coordinateInterval castWalls.coord ceiling) := by
    rw [coords]
    exact enclosed p ((Finset.mem_insert.mp (columns ▸ pm)).resolve_left ne)
  have noExit {j : Fin long.length} (cross : blocks.index j.castSucc ≠ blocks.index j.succ)
      (exit : blocks.index (leftTunnelColumn long j) = i) : False := by
    have pm := blocks.mem_columns.mpr exit.symm
    rcases Finset.mem_insert.mp (columns ▸ pm) with roof | low
    · obtain ⟨k, crosses, lower⟩ := blocks.exists_lower_exit_at_covered_ceiling chain stations checked
        top covered cross roof
      exact noLowerExit crosses lower
    · exact noLowerExit cross low
  let result : blocks.LocalWallOrder height i :=
    ⟨castWalls, by
      intro p q pm qm ov low
      rw [coords]
      exact nesting (columns ▸ pm) (columns ▸ qm) ov low, by
      intro j cross p incident pm a
      by_cases roof : p = ceiling
      · subst p
        exact castWalls.exposed_of_enclosing gm encloses _ a
      · have port : p = leftTunnelColumn long j ∨ p = rightTunnelColumn long j := by
          cases travel : goingRight long j.val <;>
            simpa [GapIncident,leftTunnelColumn,rightTunnelColumn,travel,or_comm] using incident
        have right := port.resolve_left (fun eq => noExit cross (eq ▸ (blocks.mem_columns.mp pm).symm))
        subst p
        exact (exposedCast _ _).mpr (free j ⟨cross,(blocks.mem_columns.mp pm).symm,roof⟩ a)⟩
  exact blocks.hasCheckedComponentOrder_of_outermost top gm (fun {_} => highest) result encloses
    (fun _ cross _ exit => (noExit cross exit).elim)

/-- If every exterior port is on the terminal gap itself, they
cannot form a facing pair. -/
theorem Blocks.hasCheckedComponentOrder_of_covered_terminal_ray_with_ceiling_ports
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
    (ceilingPorts : ∀ {j : Fin (RayDiagram.word (pre ++ [r])).length} {p},
      blocks.index j.castSucc ≠ blocks.index j.succ →
      GapIncident p j → p ∈ blocks.columns i → p = Fin.last _)
    (smaller : ∀ short : List Junction, short.length < (RayDiagram.word (pre ++ [r])).length →
      CheckedComponentOrders short) :
    blocks.HasCheckedComponentOrder order injective i := by
  apply blocks.hasCheckedComponentOrder_of_covered_terminal_ray_with_left_ports stations checked top
    drawn marks chain columns covered _ smaller
  intro j cross low
  have member := columns.symm ▸ Finset.mem_insert_of_mem low
  have incident : GapIncident (leftTunnelColumn _ j) j := by
    cases travel : goingRight (RayDiagram.word (pre ++ [r])) j.val <;>
      simp [leftTunnelColumn, GapIncident, travel]
  have port := ceilingPorts cross incident member
  have below := (chain.mem_lowerColumns_iff_within checked).mp low
  rw [port] at below
  exact (lt_irrefl _) below.1

/-- The marked terminal gap is a covered maximum whose lower
exterior ports enter from the left. -/
structure Blocks.CoveredFinalRayWithLeftPorts {word : List Junction} {x : WordPoint word → Nat}
    {first : Bool} (blocks : Blocks first x) {height : RunIndex word → Nat}
    (i : Fin (blocks.boundaries + 1)) where
  prefixRuns : List Run
  last : Run
  retained : List RayMatching.Mark
  mark : RayMatching.Mark
  drawing : drawWord x height = prefixRuns ++ [last]
  marks : last.marks = retained ++ [mark]
  covered : GapCovered x height (Fin.last word.length)
  member : Fin.last word.length ∈ blocks.columns i
  highest : ∀ {p}, p ∈ blocks.columns i → p ≠ Fin.last word.length →
    height (gapRun word p) < height (gapRun word (Fin.last word.length))
  noLowerExit : ∀ {j : Fin word.length},
    blocks.index j.castSucc ≠ blocks.index j.succ →
    leftTunnelColumn word j ∈ blocks.columns i → leftTunnelColumn word j = Fin.last word.length

theorem Blocks.CoveredFinalRayWithLeftPorts.assemble
    {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
    {first : Bool} {blocks : Blocks first x} {i : Fin (blocks.boundaries + 1)}
    {order : WordDrawingOrder x height} {injective : Function.Injective height}
    (shape : blocks.CoveredFinalRayWithLeftPorts (height := height) i)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true)
    (top : ∀ a b : Gap word, blocks.index a = blocks.index b ↔
      topComponent checked (gapSegment order injective a) = topComponent checked (gapSegment order injective b))
    (smaller : ∀ short : List Junction, short.length < word.length → CheckedComponentOrders short) :
    blocks.HasCheckedComponentOrder order injective i := by
  obtain ⟨pre,r,keep,m,drawn,marks,covered,member,highest,noLowerExit⟩ := shape
  have read := (word_drawWord_of_order order).symm.trans (congrArg RayDiagram.word drawn)
  subst word
  obtain ⟨_, ⟨chain⟩⟩ := exists_covered_ceiling_chain order injective stations checked covered
  have columns := blocks.columns_eq_insert_lowerColumns chain checked top member highest
  apply blocks.hasCheckedComponentOrder_of_covered_terminal_ray_with_left_ports stations checked top
    drawn marks chain columns covered _ smaller
  intro j cross low
  have atCeiling := noLowerExit cross (columns.symm ▸ Finset.mem_insert_of_mem low)
  have below := (chain.mem_lowerColumns_iff_within checked).mp low
  rw [atCeiling] at below
  exact (lt_irrefl _) below.1

/-- The two opposite span sides of each interior child determine an
alternating sequence of contact sides. -/
theorem CeilingSideChain.alternating_contact_phase
    {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
    {order : WordDrawingOrder x height} {injective : Function.Injective height}
    {g : Gap word} {cut : CeilingCut x g} {b : Bool} {n : Nat}
    (chain : CeilingSideChain order injective cut b n)
    (parity : ∀ t, (chain.component t).lower.val.ofBelowHeight.SpanSidesOpposite)
    (positive : 0 < n) (t : Fin n) :
    (chain.ray t).val.val % 2 = ((chain.ray ⟨0,positive⟩).val.val % 2 + t.val) % 2 := by
  let phase := (chain.ray ⟨0,positive⟩).val.val % 2
  have opposite (a c : Fin n) (next : a.val + 1 = c.val) :
      (chain.ray a).val.val % 2 ≠ (chain.ray c).val.val % 2 := by
    have neighbor : a.succ = c.castSucc := Fin.ext next
    have lo := chain.rightStart a
    have hi := chain.leftEnd c
    rw [← neighbor] at hi
    have diff := parity a.succ (markerPoint (chain.ray a).val) (markerPoint (chain.ray c).val)
      (lo.symm.trans (spans_ofBelowHeight (chain.component a.succ).lower.val).1.symm)
      (hi.symm.trans (spans_ofBelowHeight (chain.component a.succ).lower.val).2.symm)
    change ((chain.ray a).val.val + 1) % 2 ≠ ((chain.ray c).val.val + 1) % 2 at diff
    omega
  have step (k : Nat) (bound : k < n) :
      (chain.ray ⟨k,bound⟩).val.val % 2 = (phase + k) % 2 := by
    induction k with
    | zero => simp [phase]
    | succ k ih =>
      let l : Fin n := ⟨k,Nat.lt_of_succ_lt bound⟩
      let r : Fin n := ⟨k+1,bound⟩
      have ne := opposite l r rfl
      have prev : (chain.ray l).val.val % 2 = (phase + k) % 2 := ih l.isLt
      change (chain.ray r).val.val % 2 = (phase + (k + 1)) % 2
      omega
  exact step t.val t.isLt

/-- When the ceiling fixes both span endpoints, the open side chains
inherit their contact and exterior parities from the child spans. -/
theorem Blocks.phase_and_end_ports_of_span_parities
    {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat} {g : Gap word}
    {first : Bool} (blocks : Blocks first x) {i : Fin (blocks.boundaries + 1)}
    {order : WordDrawingOrder x height} {injective : Function.Injective height}
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true)
    (top : ∀ a b : Gap word, blocks.index a = blocks.index b ↔
      topComponent checked (gapSegment order injective a) = topComponent checked (gapSegment order injective b))
    (gm : g ∈ blocks.columns i)
    (highest : ∀ p ∈ blocks.columns i, p ≠ g → height (gapRun word p) < height (gapRun word g))
    (cut : CeilingCut x g) {b : Bool} {n : Nat} (chain : CeilingSideChain order injective cut b n)
    (leftEdge : (gapSegment order injective g).spanLeft = x (gapLeft word g))
    (rightEdge : (gapSegment order injective g).spanRight = x (gapRight word g))
    (parity : ∀ k, (chain.component k).lower.val.ofBelowHeight.SpanSidesOpposite) :
    ∃ phase : Nat, (∀ k : Fin n, (chain.ray k).val.val % 2 = (phase + k.val) % 2) ∧
      cut.EndPorts chain blocks i phase := by
  let emptyPhase := if b then (gapLeft word g).val % 2 else ((gapRight word g).val + 1) % 2
  have plan : ∃ phase : Nat, (∀ k : Fin n, (chain.ray k).val.val % 2 = (phase + k.val) % 2) ∧
      (n = 0 → phase = emptyPhase) := by
    by_cases nonempty : 0 < n
    · exact ⟨_,chain.alternating_contact_phase parity nonempty,fun h => (nonempty.ne' h).elim⟩
    · exact ⟨emptyPhase,fun k => (nonempty (Nat.zero_lt_of_lt k.isLt)).elim,fun _ => rfl⟩
  obtain ⟨phase,alternates,empty⟩ := plan
  have edges (k : Fin (n + 1)) :
      x (gapLeft word g) ≤ (chain.component k).spanLeft ∧
      (chain.component k).spanRight ≤ x (gapRight word g) := by
    let lower := (chain.component k).lower
    obtain ⟨p,atP⟩ := (gapSegment_bijective order injective).2 lower.val.ofBelowHeight
    have own : chain.Owns k p := by
      change (gapSegment order injective p).Within lower.val.ofBelowHeight
      rw [atP]
      exact Within.refl _
    have under := (chain.mem_columns_iff_within_side checked).mp (chain.mem_columns.mpr ⟨k,own⟩)
    have bounds := (atP ▸ under.2.1).span_nested
    simpa only [spans_ofBelowHeight, leftEdge, rightEdge] using bounds
  have leftInterface {j : Fin word.length} (cross : blocks.index j.castSucc ≠ blocks.index j.succ)
      (enter : blocks.index (rightTunnelColumn word j) = i) : x (gapLeft word g) = x (markerPoint j) :=
    leftEdge.symm.trans ((blocks.span_edges_at_interfaces checked top gm (fun {_} => highest _) cross).1 enter)
  have rightInterface {j : Fin word.length} (cross : blocks.index j.castSucc ≠ blocks.index j.succ)
      (exit : blocks.index (leftTunnelColumn word j) = i) : x (gapRight word g) = x (markerPoint j) :=
    rightEdge.symm.trans ((blocks.span_edges_at_interfaces checked top gm (fun {_} => highest _) cross).2 exit)
  have columns := chain.columns_eq_sideColumns cut checked top gm highest
  refine ⟨phase,alternates,?_⟩
  intro j p pm port leaving
  have locate := cut.lower_port_at_ceiling_end order highest (fun {_} => leftInterface)
    (fun {_} => rightInterface) pm port leaving
  obtain ⟨k,own⟩ := chain.mem_columns.mp (columns.symm ▸ pm)
  have reaches := chain.owner_at_ceiling_end checked own
  cases b
  · have atEnd := reaches.2 locate.1.symm.le
    refine ⟨atEnd ▸ own,?_⟩
    by_cases zero : n = 0
    · have same := RayStationStack.coincident_point_parity order injective stations checked locate.2
      change (gapRight word g).val % 2 = (j.val + 1) % 2 at same
      rw [empty zero,zero]
      change j.val % 2 = (((gapRight word g).val + 1) % 2 + 0) % 2
      omega
    · let t : Fin n := ⟨n-1,by omega⟩
      have next : t.succ = Fin.last n := Fin.ext (by change n - 1 + 1 = n; omega)
      have start := chain.rightStart t
      rw [next] at start
      have edge : (chain.component (Fin.last n)).spanRight = x (markerPoint j) := by
        have bound := (chain.owner_bounds (atEnd ▸ own : chain.Owns (Fin.last n) p)).2
        exact (le_antisymm (edges _).2 (locate.1.symm.trans_le bound)).trans locate.2
      have neq := parity (Fin.last n) (markerPoint (chain.ray t).val) (markerPoint j)
        (start.symm.trans (spans_ofBelowHeight (chain.component (Fin.last n)).lower.val).1.symm)
        (edge.symm.trans (spans_ofBelowHeight (chain.component (Fin.last n)).lower.val).2.symm)
      change ((chain.ray t).val.val + 1) % 2 ≠ (j.val + 1) % 2 at neq
      have last := alternates t
      change (chain.ray t).val.val % 2 = (phase + (n-1)) % 2 at last
      omega
  · have atEnd := reaches.1 locate.1.le
    refine ⟨atEnd ▸ own,?_⟩
    by_cases zero : n = 0
    · have same := RayStationStack.coincident_point_parity order injective stations checked locate.2
      change (gapLeft word g).val % 2 = (j.val + 1) % 2 at same
      rw [empty zero]
      change j.val % 2 = ((gapLeft word g).val % 2 + 1) % 2
      omega
    · let t : Fin n := ⟨0,Nat.pos_of_ne_zero zero⟩
      have finish : (chain.component 0).spanRight = x (markerPoint (chain.ray t).val) := chain.leftEnd t
      have edge : (chain.component 0).spanLeft = x (markerPoint j) := by
        have bound := (chain.owner_bounds (atEnd ▸ own : chain.Owns 0 p)).1
        exact (le_antisymm (bound.trans_eq locate.1) (edges _).1).trans locate.2
      have neq := parity 0 (markerPoint j) (markerPoint (chain.ray t).val)
        (edge.symm.trans (spans_ofBelowHeight (chain.component 0).lower.val).1.symm)
        (finish.symm.trans (spans_ofBelowHeight (chain.component 0).lower.val).2.symm)
      change (j.val + 1) % 2 ≠ ((chain.ray t).val.val + 1) % 2 at neq
      have first := alternates t
      change (chain.ray t).val.val % 2 = (phase+0) % 2 at first
      omega

/-- Every other gap in a terminal component is on the side of the
ceiling cut occupied by the prefix of the word. -/
theorem CeilingCut.mem_terminal_prefix_side
    {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat} {first : Bool}
    {blocks : Blocks first x} {i : Fin (blocks.boundaries + 1)}
    (cut : CeilingCut x (Fin.last word.length)) (order : WordDrawingOrder x height)
    {p : Gap word} (pm : p ∈ blocks.columns i) (ne : p ≠ Fin.last word.length) :
    p ∈ cut.sideColumns blocks i (goingRight word word.length) := by
  let g := Fin.last word.length
  let b := goingRight word word.length
  have outside := cut.excludes p ne
  have other : ¬ p ∈ cut.sideColumns blocks i (!b) := by
    intro mem
    have leads := cut.side_columns_before_after order mem
    change (if (Bool.not b == goingRight word g.val) then p.val < g.val else g.val < p.val) at leads
    have direction : goingRight word g.val = b := rfl
    rw [direction] at leads
    have after : g.val < p.val := by cases hd : b <;> simpa [hd] using leads
    exact (Nat.not_lt_of_ge (Nat.le_of_lt_succ p.isLt)) after
  change p ∈ cut.sideColumns blocks i b
  apply cut.mem_sideColumns.mpr ⟨pm,ne,?_⟩
  cases hd : b
  · exact outside.resolve_left (fun left => other (cut.mem_sideColumns.mpr
      ⟨pm,ne,by simpa [hd] using left⟩))
  · exact outside.resolve_right (fun right => other (cut.mem_sideColumns.mpr
      ⟨pm,ne,by simpa [hd] using right⟩))

/-- The ray preceding a final turn lies inside the ceiling if an empty
cut crosses the ceiling but does not cross the attaching gap. -/
private theorem previous_ray_inside_uncovered_final_turn
    {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
    (order : WordDrawingOrder x height) (cut : CeilingCut x (Fin.last word.length))
    {j k : Fin word.length} (last : j.succ = Fin.last word.length) (before : k.succ = j.castSucc)
    (turn : (word.get j).switchWalls = false) :
    InGap x (markerPoint k) (Fin.last word.length) := by
  let g := Fin.last word.length
  let p := j.castSucc
  have atTurn : g.castSucc = markerPoint j := Fin.ext (congrArg Fin.val last).symm
  have atPrev : p.castSucc = markerPoint k := Fin.ext (congrArg Fin.val before).symm
  have atAttach : p.succ = markerPoint j := Fin.ext rfl
  have ne : p ≠ g := fun eq => j.isLt.ne (congrArg Fin.val eq)
  have outside := cut.excludes p ne
  have cutWithin := cut.inside
  have flip := travel_reverses_at_turn turn
  change goingRight word j.succ.val = !goingRight word p.val at flip
  rw [last] at flip
  change goingRight word g.val = !goingRight word p.val at flip
  have width := order.gaps p
  change x (gapLeft word g) < x (markerPoint k) ∧ x (markerPoint k) < x (gapRight word g)
  cases facing : goingRight word g.val
  · have opposite : goingRight word p.val = true := by
      rw [facing] at flip
      cases heading : goingRight word p.val <;> simp [heading] at flip ⊢
    have pLeft : gapLeft word p = markerPoint k := (ite_eq_left opposite).trans atPrev
    have pRight : gapRight word p = markerPoint j := (ite_eq_left opposite).trans atAttach
    have gRight : gapRight word g = markerPoint j := (ite_eq_right (Bool.eq_false_iff.mp facing)).trans atTurn
    rw [pLeft,pRight] at width outside
    rw [gRight] at cutWithin ⊢
    have right := outside.resolve_left (fun h => cutWithin.2.not_ge h)
    exact ⟨cutWithin.1.trans_lt right,width⟩
  · have opposite : goingRight word p.val = false := by
      rw [facing] at flip
      cases heading : goingRight word p.val <;> simp [heading] at flip ⊢
    have pLeft : gapLeft word p = markerPoint j := (ite_eq_right (Bool.eq_false_iff.mp opposite)).trans atAttach
    have pRight : gapRight word p = markerPoint k := (ite_eq_right (Bool.eq_false_iff.mp opposite)).trans atPrev
    have gLeft : gapLeft word g = markerPoint j := (ite_eq_left facing).trans atTurn
    rw [pLeft,pRight] at width outside
    rw [gLeft] at cutWithin ⊢
    have left := outside.resolve_right (fun h => h.not_ge cutWithin.1)
    exact ⟨width,left.trans_lt cutWithin.2⟩

/-- The ray immediately before an uncovered final turn at a child
root is the first or last contact of the nonempty side chain. -/
theorem CeilingSideChain.final_turn_contacts_end_child
    {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
    {first : Bool} {blocks : Blocks first x} {i : Fin (blocks.boundaries + 1)}
    {order : WordDrawingOrder x height} {injective : Function.Injective height}
    {cut : CeilingCut x (Fin.last word.length)} {n : Nat}
    (chain : CeilingSideChain order injective cut (goingRight word word.length) n)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true)
    (top : ∀ a b : Gap word, blocks.index a = blocks.index b ↔
      topComponent checked (gapSegment order injective a) = topComponent checked (gapSegment order injective b))
    (gm : Fin.last word.length ∈ blocks.columns i)
    (columns : chain.columns = cut.sideColumns blocks i (goingRight word word.length))
    {j k : Fin word.length} (last : j.succ = Fin.last word.length) (before : k.succ = j.castSucc)
    (turn : (word.get j).switchWalls = false) (ray : (word.get k).switchWalls = true)
    (lower : LowerComponent (gapSegment order injective (Fin.last word.length)))
    (root : gapSegment order injective j.castSucc = lower.val.ofBelowHeight) :
    ∃ c : Fin n, x (markerPoint k) = x (markerPoint (chain.ray c).val) ∧
      if goingRight word word.length then c.val = 0 ∧ chain.Owns 0 j.castSucc
      else c.val + 1 = n ∧ chain.Owns (Fin.last n) j.castSucc := by
  let g := Fin.last word.length
  let p := j.castSucc
  have pass := previous_ray_inside_uncovered_final_turn order cut last before turn
  have visible := visible_to_ceiling_of_ray_at_lower_root order injective stations ray
    (Or.inr before.symm) pass lower root
  let seg := gapSegment order injective
  obtain ⟨left,right,_⟩ := visible_ceiling_joins_lower_components order injective checked visible
  have belongs (q : Gap word) (under : (seg q).Within (seg g)) (low : (seg q).height < (seg g).height) :
      q ∈ chain.columns := by
    have roots := (topComponent_eq_iff_common_container checked).mpr ⟨seg g,under,Within.refl _⟩
    have qm : q ∈ blocks.columns i := blocks.mem_columns.mpr
      ((blocks.mem_columns.mp gm).trans ((top q g).mpr roots).symm)
    rw [columns]
    exact cut.mem_terminal_prefix_side order qm (fun eq => (lt_irrefl _) (eq ▸ low))
  obtain ⟨lRun,rRun⟩ := adjacent_ray_runs k ray
  have lLow : (seg (leftTunnelColumn word k)).height < (seg g).height := by
    simpa only [seg,Segment.height,gapSegment_height,lRun] using visible.2.2.1
  have rLow : (seg (rightTunnelColumn word k)).height < (seg g).height := by
    simpa only [seg,Segment.height,gapSegment_height,rRun] using visible.2.2.1
  have lm := belongs _ left lLow
  have rm := belongs _ right rLow
  have keep : RetainedCut chain.columns k := by
    cases headed : goingRight word k.val
    · exact ⟨by simpa [rightTunnelColumn,headed] using rm,by simpa [leftTunnelColumn,headed] using lm⟩
    · exact ⟨by simpa [leftTunnelColumn,headed] using lm,by simpa [rightTunnelColumn,headed] using rm⟩
  obtain ⟨contact,lIndex,rIndex,aligned⟩ := chain.contact_indices_of_visible_ray checked keep visible
  have flip := travel_reverses_at_turn turn
  change goingRight word j.succ.val = !goingRight word p.val at flip
  rw [last] at flip
  change goingRight word g.val = !goingRight word p.val at flip
  have rayDir : goingRight word k.val = goingRight word p.val := by
    change goingRight word k.castSucc.val = goingRight word j.castSucc.val
    rw [← before]
    exact congrArg (fun w : RunIndex word => w.val % 2 == 0) (ray_same_run k ray)
  have atTurn : g.castSucc = markerPoint j := Fin.ext (congrArg Fin.val last).symm
  have atAttach : p.succ = markerPoint j := Fin.ext rfl
  refine ⟨contact,aligned,?_⟩
  change if goingRight word g.val then contact.val = 0 ∧ chain.Owns 0 p
    else contact.val + 1 = n ∧ chain.Owns (Fin.last n) p
  cases facing : goingRight word g.val <;> simp only [Bool.false_eq_true,ite_false,ite_true]
  · have heading : goingRight word p.val = true := by
      rw [facing] at flip
      cases dir : goingRight word p.val <;> simp [dir] at flip ⊢
    have port : rightTunnelColumn word k = p := by
      rw [rightTunnelColumn,rayDir.trans heading,ite_eq_left rfl]
      exact before
    have own := (chain.index_eq_iff_owns checked rm).mp rIndex
    rw [port] at own
    have pEnd : gapRight word p = markerPoint j := (ite_eq_left heading).trans atAttach
    have gEnd : gapRight word g = markerPoint j :=
      (ite_eq_right (Bool.eq_false_iff.mp facing)).trans atTurn
    have atEnd := (chain.owner_at_ceiling_end checked own).2 (congrArg x (gEnd.trans pEnd.symm)).le
    exact ⟨congrArg Fin.val atEnd,atEnd ▸ own⟩
  · have heading : goingRight word p.val = false := by
      rw [facing] at flip
      cases dir : goingRight word p.val <;> simp [dir] at flip ⊢
    have port : leftTunnelColumn word k = p := by
      rw [leftTunnelColumn,rayDir.trans heading,ite_eq_right Bool.false_ne_true]
      exact before
    have own := (chain.index_eq_iff_owns checked lm).mp lIndex
    rw [port] at own
    have pEnd : gapLeft word p = markerPoint j :=
      (ite_eq_right (Bool.eq_false_iff.mp heading)).trans atAttach
    have gEnd : gapLeft word g = markerPoint j := (ite_eq_left facing).trans atTurn
    have atEnd := (chain.owner_at_ceiling_end checked own).1 (congrArg x (pEnd.trans gEnd.symm)).le
    exact ⟨congrArg Fin.val atEnd,atEnd ▸ own⟩

/-- For an uncovered final turn at a child root, a preceding ray
determines the folded side of the turn and all its exterior lower ports. -/
theorem Blocks.end_ports_of_uncovered_final_turn_after_ray
    {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
    {first : Bool} (blocks : Blocks first x) {i : Fin (blocks.boundaries + 1)}
    {order : WordDrawingOrder x height} {injective : Function.Injective height}
    {cut : CeilingCut x (Fin.last word.length)} {n : Nat}
    (chain : CeilingSideChain order injective cut (goingRight word word.length) n)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true)
    (top : ∀ a b : Gap word, blocks.index a = blocks.index b ↔
      topComponent checked (gapSegment order injective a) = topComponent checked (gapSegment order injective b))
    (gm : Fin.last word.length ∈ blocks.columns i)
    (highest : ∀ {p}, p ∈ blocks.columns i → p ≠ Fin.last word.length →
      height (gapRun word p) < height (gapRun word (Fin.last word.length)))
    {j k : Fin word.length} (last : j.succ = Fin.last word.length) (before : k.succ = j.castSucc)
    (turn : (word.get j).switchWalls = false) (ray : (word.get k).switchWalls = true)
    (lower : LowerComponent (gapSegment order injective (Fin.last word.length)))
    (root : gapSegment order injective j.castSucc = lower.val.ofBelowHeight)
    (parity : ∀ t, (chain.component t).lower.val.ofBelowHeight.SpanSidesOpposite) :
    ∃ phase : Nat, (∀ t : Fin n, (chain.ray t).val.val % 2 = (phase + t.val) % 2) ∧
      cut.EndPorts chain blocks i phase := by
  let g := Fin.last word.length
  let seg := gapSegment order injective
  have columns := chain.columns_eq_sideColumns cut checked top gm (fun _ => highest)
  obtain ⟨contact,atK,attached⟩ :=
    chain.final_turn_contacts_end_child stations checked top gm columns last before turn ray lower root
  let phase := (chain.ray ⟨0,Nat.zero_lt_of_lt contact.isLt⟩).val.val % 2
  have alternates : ∀ t : Fin n, (chain.ray t).val.val % 2 = (phase + t.val) % 2 :=
    chain.alternating_contact_phase parity (Nat.zero_lt_of_lt contact.isLt)
  have contactSide := RayStationStack.coincident_point_parity order injective stations checked atK
  change (k.val + 1) % 2 = ((chain.ray contact).val.val + 1) % 2 at contactSide
  have phaseEq := alternates contact
  have step : k.val + 1 = j.val := congrArg Fin.val before
  refine ⟨phase,alternates,?_⟩
  intro c p pm incident port
  have pmIn := (cut.mem_sideColumns.mp pm).1
  have pne := (cut.mem_sideColumns.mp pm).2.1
  have side := (cut.mem_sideColumns.mp pm).2.2
  have inner (t : Fin (n + 1)) : (chain.component t).lower.val.ofBelowHeight.Within (seg g) := by
    obtain ⟨q,atQ⟩ := (gapSegment_bijective order injective).2 (chain.component t).lower.val.ofBelowHeight
    have own : chain.Owns t q := by
      change (seg q).Within (chain.component t).lower.val.ofBelowHeight
      rw [show seg q = _ from atQ]
      exact Within.refl _
    exact atQ ▸ ((chain.mem_columns_iff_within_side checked).mp (chain.mem_columns.mpr ⟨t,own⟩)).2.1
  have turnCase (cg : GapIncident g c) : c = j ∧ p = j.castSucc := by
    have neq : c.castSucc ≠ g := fun eq => c.isLt.ne (congrArg Fin.val eq)
    have atEnd : c.succ = g := cg.resolve_left (fun eq => neq eq.symm) |>.symm
    have same : c = j := Fin.ext (Nat.succ.inj (congrArg Fin.val (atEnd.trans last.symm)))
    exact ⟨same,(incident.resolve_right (fun eq => pne (eq.trans atEnd))).trans (congrArg Fin.castSucc same)⟩
  rcases port with turns | cross
  · obtain ⟨cj,pj⟩ := turnCase turns
    subst c
    subst p
    by_cases dir : goingRight word word.length = true
    · rw [ite_eq_left dir] at attached ⊢
      exact ⟨attached.2,by omega⟩
    · rw [ite_eq_right dir] at attached ⊢
      exact ⟨attached.2,by omega⟩
  obtain ⟨t,own⟩ := chain.mem_columns.mp (columns.symm ▸ pm)
  have rayC := (blocks.atBoundary c cross).1
  have atPort : p = rightTunnelColumn word c ∨ p = leftTunnelColumn word c := by
    cases dir : goingRight word c.val <;>
      simpa [GapIncident,leftTunnelColumn,rightTunnelColumn,dir,or_comm] using incident
  have idx := (blocks.mem_columns.mp pmIn).symm
  rcases atPort with rfl | rfl
  · have edge := (blocks.span_edges_at_interfaces checked top gm (@highest) cross).1 idx
    have atPoint := congrArg x (adjacent_ray_gaps c rayC).2
    have le : x (gapLeft word (rightTunnelColumn word c)) ≤ x (gapLeft word g) :=
      atPoint.trans edge.symm |>.le.trans (span_bounds (Within.refl (seg g))).1
    have first := (chain.owner_at_ceiling_end checked own).1 le
    have atOwn : chain.Owns 0 (rightTunnelColumn word c) := first ▸ own
    by_cases dir : goingRight word word.length = true
    · rw [ite_eq_left dir] at side attached ⊢
      have lo := (chain.owner_bounds atOwn).1.trans_eq atPoint
      have nested := (inner 0).span_nested.1
      rw [(spans_ofBelowHeight _).1,edge] at nested
      have atEdge : (chain.component 0).spanLeft = x (markerPoint c) := le_antisymm lo nested
      let firstContact : Fin n := ⟨0,Nat.zero_lt_of_lt contact.isLt⟩
      have atFirst : firstContact = contact := Fin.ext attached.1.symm
      have hi := chain.leftEnd firstContact
      have diff := parity 0 (markerPoint c) (markerPoint (chain.ray firstContact).val)
        (atEdge.symm.trans (spans_ofBelowHeight _).1.symm)
        (hi.symm.trans (spans_ofBelowHeight _).2.symm)
      change (c.val + 1) % 2 ≠ ((chain.ray firstContact).val.val + 1) % 2 at diff
      rw [atFirst] at diff
      exact ⟨atOwn,by omega⟩
    · rw [ite_eq_right dir] at side
      exact (side.not_ge (le.trans cut.inside.1)).elim
  · have edge := (blocks.span_edges_at_interfaces checked top gm (@highest) cross).2 idx
    have atPoint := congrArg x (adjacent_ray_gaps c rayC).1
    have le : x (gapRight word g) ≤ x (gapRight word (leftTunnelColumn word c)) :=
      (span_bounds (Within.refl (seg g))).2.trans (edge.trans atPoint.symm).le
    have finish := (chain.owner_at_ceiling_end checked own).2 le
    have atOwn : chain.Owns (Fin.last n) (leftTunnelColumn word c) := finish ▸ own
    by_cases dir : goingRight word word.length = true
    · rw [ite_eq_left dir] at side
      exact (cut.inside.2.not_ge (le.trans side)).elim
    · rw [ite_eq_right dir] at side attached ⊢
      have hi := atPoint.symm.trans_le (chain.owner_bounds atOwn).2
      have nested := (inner (Fin.last n)).span_nested.2
      rw [(spans_ofBelowHeight _).2,edge] at nested
      have atEdge : (chain.component (Fin.last n)).spanRight = x (markerPoint c) := le_antisymm nested hi
      have atLast : contact.succ = Fin.last n := Fin.ext attached.1
      have lo := chain.rightStart contact
      rw [atLast] at lo
      have diff := parity (Fin.last n) (markerPoint (chain.ray contact).val) (markerPoint c)
        (lo.symm.trans (spans_ofBelowHeight _).1.symm)
        (atEdge.symm.trans (spans_ofBelowHeight _).2.symm)
      change ((chain.ray contact).val.val + 1) % 2 ≠ (c.val + 1) % 2 at diff
      exact ⟨atOwn,by omega⟩

set_option maxHeartbeats 1600000 in
/-- The checked prefix supplies the lower orders for an uncovered
final turn anchored at a preceding ray. The attaching child encloses
its exterior ports even if its span extends beyond the ceiling itself. -/
theorem FinalTurnAfterRay.assemble
    {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
    {first : Bool} {blocks : Blocks first x} {i : Fin (blocks.boundaries + 1)}
    {order : WordDrawingOrder x height} {injective : Function.Injective height}
    (shape : FinalTurnAfterRay order injective)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true)
    (top : ∀ a b : Gap word, blocks.index a = blocks.index b ↔
      topComponent checked (gapSegment order injective a) = topComponent checked (gapSegment order injective b))
    (gm : Fin.last word.length ∈ blocks.columns i)
    (highest : ∀ {p}, p ∈ blocks.columns i → p ≠ Fin.last word.length →
      height (gapRun word p) < height (gapRun word (Fin.last word.length)))
    (smaller : ∀ w : List Junction, w.length < word.length → CheckedComponentOrders w)
    (smallerParity : ∀ w : List Junction, w.length < word.length → CheckedSpanSides w) :
    blocks.HasCheckedComponentOrder order injective i := by
  obtain ⟨pre,r,drawn,nonempty,unmarked,cut,j,k,last,before,ray,lower,inside,root⟩ := shape
  have read := (word_drawWord_of_order order).symm.trans (congrArg RayDiagram.word drawn)
  subst word
  let word := RayDiagram.word (pre ++ [r])
  let g := Fin.last word.length
  let seg := gapSegment order injective
  let b := goingRight word word.length
  have lengthRead := word_snoc_unmarked pre.dropLast (pre.getLast nonempty) r unmarked
  rw [List.dropLast_append_getLast nonempty] at lengthRead
  have length : word.length = (RayDiagram.word pre).length + 1 := by
    change (RayDiagram.word (pre ++ [r])).length = _
    rw [lengthRead,List.length_append,List.length_singleton]
  have shorter : (RayDiagram.word pre).length < word.length := length ▸ Nat.lt_succ_self _
  have idx : j.val + 1 = word.length := congrArg Fin.val last
  have attachIndex : j.val = (RayDiagram.word pre).length := Nat.succ.inj (idx.trans length)
  have turn : (word.get j).switchWalls = false := by
    have letter : word[j.val]? = some (if r.height < (pre.getLast nonempty).height then Junction.east else Junction.west) := by
      rw [attachIndex]
      change (RayDiagram.word (pre ++ [r]))[(RayDiagram.word pre).length]? = _
      rw [lengthRead,List.getElem?_append_right le_rfl]
      simp
    have value : word.get j = if r.height < (pre.getLast nonempty).height then Junction.east else Junction.west :=
      Option.some.inj ((List.getElem?_eq_getElem j.isLt).symm.trans letter)
    rw [value]
    split <;> rfl
  have whole : check (pre ++ [r]) = true := drawn ▸ checked
  have run := (Segment.ofColumn_first_of_final_run nonempty whole g length).1
  have maximal := final_gap_isTop blocks checked top drawn rfl gm (fun _ => highest)
  have rootTop := (blocks.highest_gap_eq_top_root checked top gm (@highest)).symm ▸
    (topComponent checked (seg g)).property
  have pLow : (seg j.castSucc).height < (seg g).height := by
    rw [show seg j.castSucc = _ from root]
    exact (mem_belowHeight.mp lower.val.runMem).2
  have pWithin : (seg j.castSucc).Within (seg g) := by
    rw [show seg j.castSucc = _ from root]
    exact inside
  have roots := (topComponent_eq_iff_common_container checked).mpr ⟨seg g,pWithin,Within.refl _⟩
  have pm : j.castSucc ∈ blocks.columns i := blocks.mem_columns.mpr
    ((blocks.mem_columns.mp gm).trans ((top j.castSucc g).mpr roots).symm)
  have ne : j.castSucc ≠ g := fun eq => j.isLt.ne (congrArg Fin.val eq)
  have nonemptySide := cut.side_nonempty_of_mem_sideColumns checked top gm (fun _ => highest)
    (cut.mem_terminal_prefix_side order pm ne)
  obtain ⟨n,⟨chain⟩⟩ := blocks.exists_ceiling_side_chain cut order injective stations checked gm
    (fun _ => highest) b nonemptySide
  have columns := chain.columns_eq_sideColumns cut checked top gm (fun _ => highest)
  have childUnder (t : Fin (n + 1)) : (chain.component t).lower.val.ofBelowHeight.Within (seg g) := by
    obtain ⟨q,atQ⟩ := (gapSegment_bijective order injective).2 (chain.component t).lower.val.ofBelowHeight
    have own : chain.Owns t q := by
      change (seg q).Within (chain.component t).lower.val.ofBelowHeight
      rw [show seg q = _ from atQ]
      exact Within.refl _
    exact atQ ▸ ((chain.mem_columns_iff_within_side checked).mp (chain.mem_columns.mpr ⟨t,own⟩)).2.1
  have parity (t : Fin (n + 1)) : (chain.component t).lower.val.ofBelowHeight.SpanSidesOpposite :=
    spanParity_of_lower_component_of_top_final_turn (chain.component t).lower (childUnder t)
      stations checked drawn whole nonempty unmarked maximal run (smallerParity _ shorter)
  obtain ⟨phase,alternates,ends⟩ := blocks.end_ports_of_uncovered_final_turn_after_ray
    chain stations checked top gm (@highest) last before turn ray lower root parity
  let partition := chain.partition first phase stations checked alternates
  have owns (t) (p : Gap word) : p ∈ partition.part t ↔ chain.Owns t p :=
    chain.mem_partition_part first phase stations checked alternates
  have attachRoot {t : Fin (n + 1)} (own : chain.Owns t j.castSucc) :
      seg j.castSucc = (chain.component t).lower.val.ofBelowHeight := by
    have under : lower.val.ofBelowHeight.Within (chain.component t).lower.val.ofBelowHeight := root ▸ own
    exact root.trans (congrArg Segment.ofBelowHeight (lower.property _ (within_ofBelowHeight_iff.mp under)))
  have data (t : Fin (n + 1)) :
      ∃ out : partition.ChildOrder height t, ∀ p ∈ partition.part t,
        (∀ q ∈ partition.part t, q ≠ p → height (gapRun word q) < height (gapRun word p)) →
        ∀ q ∈ partition.part t, q ≠ p →
          InsideTunnel (coordinateInterval out.order.coord q) (coordinateInterval out.order.coord p) := by
    obtain ⟨p,inRoof,low,component⟩ := partition.lower_component_columns t drawn whole
      (chain.component t).lower (childUnder t) (owns t)
    refine partition.exists_child_order_of_maximal_final_run_with_enclosure order injective
      drawn whole nonempty _ run (CeilingCut.maximal_unmarked_final_run unmarked _ run maximal)
      p inRoof low component (fun a am al => Or.inl ?_) (smaller _ shorter)
    have atAttach : a = j.castSucc := Fin.ext (al.trans attachIndex.symm)
    subst a
    intro q qm ne
    have under : (seg q).Within (seg j.castSucc) := (attachRoot ((owns t _).mp am)).symm ▸ (owns t q).mp qm
    have strict := lt_of_le_of_ne under.height_le
      (fun eq => ne (gapSegment_injective order injective (under.eq_of_height_eq checked eq)))
    simpa only [seg,Segment.height,gapSegment_height] using strict
  choose children enclosesChild using data
  obtain ⟨oneSide,compare⟩ := cut.exists_side_wall_order_of_chain_with_comparisons
    checked stations top gm (fun _ => highest) phase chain alternates children ends
  have none (d : Bool) (other : d ≠ b) : cut.sideColumns blocks i d = ∅ := by
    apply Finset.not_nonempty_iff_eq_empty.mp
    rintro ⟨p,pm⟩
    have near := cut.side_columns_before_after order pm
    have outside : g.val < p.val := by
      change (if d == b then p.val < g.val else g.val < p.val) at near
      simpa [other] using near
    exact (Nat.not_lt_of_ge (Nat.le_of_lt_succ p.isLt)) outside
  let sides (d : Bool) : CeilingCut.SideWallOrder blocks g height (cut.sideColumns blocks i d) :=
    if equal : d = b then equal.symm ▸ oneSide else CeilingCut.SideWallOrder.of_empty (none d equal)
  have atSide : sides b = oneSide := by simp [sides]
  obtain ⟨result,_,enclosed,_⟩ := cut.exists_local_wall_order_of_compatible_side_orders order gm
    (fun _ => highest) true (fun d => (sides d).order) (fun d => (sides d).nested) (fun d => (sides d).free) (by
      intro c a p turnAt cross inc pMem pNe _
      have trim {z : Fin word.length} (inc : IncidentCut (cut.sideColumns blocks i true ∪
          cut.sideColumns blocks i false) g z) :
          z = j ∧ portColumn g z = j.castSucc ∧ portColumn g z ∈ cut.sideColumns blocks i b := by
        have ne : z.castSucc ≠ g := fun eq => z.isLt.ne (congrArg Fin.val eq)
        rcases inc with ⟨eq,_⟩ | ⟨eq,mem⟩
        · exact (ne eq).elim
        · have sj : z = j := Fin.ext (Nat.succ.inj (congrArg Fin.val (eq.trans last.symm)))
          have atP : portColumn g z = z.castSucc := ite_eq_right ne
          have sideMem : z.castSucc ∈ cut.sideColumns blocks i b := by
            rcases Finset.mem_union.mp mem with yes | no
            · exact cut.mem_terminal_prefix_side order (cut.mem_sideColumns.mp yes).1 ne
            · exact cut.mem_terminal_prefix_side order (cut.mem_sideColumns.mp no).1 ne
          exact ⟨sj,atP.trans (congrArg Fin.castSucc sj),atP.symm ▸ sideMem⟩
      obtain ⟨cj,atQ,qMem⟩ := trim turnAt
      have pSide := cut.mem_terminal_prefix_side order pMem pNe
      have atQ' : portColumn g c = c.castSucc := cj.symm ▸ atQ
      have cg : GapIncident g c := Or.inr (cj.symm ▸ last.symm)
      have pEnd := ends a pSide inc (Or.inr cross)
      have qEnd := ends c qMem (Or.inl atQ') (Or.inl cg)
      by_cases same : p = portColumn g c
      · exact Or.inl same
      refine Or.inr ⟨b,pSide,qMem,?_⟩
      rw [atSide]
      have lift (t : Fin (n + 1)) (pOwn : chain.Owns t p) (qOwn : chain.Owns t (portColumn g c)) :
          InsideTunnel (coordinateInterval oneSide.order.coord p)
            (coordinateInterval oneSide.order.coord (portColumn g c)) := by
        have pPart := (owns _ _).mpr pOwn
        have qPart := (owns _ _).mpr qOwn
        have high (q : Gap word) (qm : q ∈ partition.part t) (ne : q ≠ portColumn g c) :
            height (gapRun word q) < height (gapRun word (portColumn g c)) := by
          rw [atQ] at qOwn ne ⊢
          have under : (seg q).Within (seg j.castSucc) := (attachRoot qOwn).symm ▸ (owns _ _).mp qm
          have low := lt_of_le_of_ne under.height_le
            (fun eq => ne (gapSegment_injective order injective (under.eq_of_height_eq checked eq)))
          simpa only [seg,Segment.height,gapSegment_height] using low
        have inside := enclosesChild t _ qPart high _ pPart same
        exact ⟨(compare t qPart pPart).mpr inside.1,(compare t pPart qPart).mpr inside.2⟩
      by_cases side : b = true
      · have pa := (ite_eq_left side) ▸ pEnd
        have qa := (ite_eq_left side) ▸ qEnd
        exact lift 0 pa.1 qa.1
      · have pa := (ite_eq_right side) ▸ pEnd
        have qa := (ite_eq_right side) ▸ qEnd
        exact lift (Fin.last n) pa.1 qa.1)
  have span := spanSidesOpposite_of_uncovered_final_run_after_ray stations checked drawn nonempty unmarked
    rootTop cut last before ray lower inside root smallerParity
  apply blocks.hasCheckedComponentOrder_of_outermost top gm (@highest) result enclosed
  intro a c cross meet enter exit same
  have lo := (blocks.span_edges_at_interfaces checked top gm (@highest) cross).1 enter
  have hi := (blocks.span_edges_at_interfaces checked top gm (@highest) meet).2 exit
  have sides := span (markerPoint a) (markerPoint c) lo.symm hi.symm
  change (a.val + 1) % 2 ≠ (c.val + 1) % 2 at sides
  omega

/-- For an uncovered marked final gap, the lower children and their
span parities both come from the clipped prefix. No spanning gaps or
separate assumptions about exterior ports are needed. -/
theorem Blocks.hasCheckedComponentOrder_of_uncovered_final_ray_of_smaller_span_parities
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
    (uncovered : ¬ GapCovered x height (Fin.last _))
    (smaller : ∀ w : List Junction, w.length < (RayDiagram.word (pre ++ [r])).length →
      CheckedComponentOrders w)
    (smallerParity : ∀ w : List Junction, w.length < (RayDiagram.word (pre ++ [r])).length →
      CheckedSpanSides w) :
    blocks.HasCheckedComponentOrder order injective i := by
  let long := RayDiagram.word (pre ++ [r])
  let g := Fin.last long.length
  let b := goingRight long long.length
  have whole : check (pre ++ [r]) = true := drawn ▸ checked
  have maximal := final_gap_isTop blocks checked top drawn rfl gm (fun _ => highest)
  obtain ⟨cut⟩ := blocks.exists_ceiling_cut_of_uncovered order gm uncovered (fun _ => highest)
  by_cases existsLower : ∃ p ∈ blocks.columns i, p ≠ g
  · obtain ⟨p,pm,pg⟩ := existsLower
    have onSide : p ∈ cut.sideColumns blocks i b := cut.mem_terminal_prefix_side order pm pg
    obtain ⟨n,⟨chain⟩⟩ := blocks.exists_ceiling_side_chain cut order injective stations checked gm
      (fun _ => highest) b (cut.side_nonempty_of_mem_sideColumns checked top gm (fun _ => highest) onSide)
    have parity (k : Fin (n + 1)) : (chain.component k).lower.val.ofBelowHeight.SpanSidesOpposite := by
      let lower := (chain.component k).lower
      obtain ⟨q,hq⟩ := (gapSegment_bijective order injective).2 lower.val.ofBelowHeight
      have owns : chain.Owns k q := by
        change (gapSegment order injective q).Within lower.val.ofBelowHeight
        rw [hq]
        exact Within.refl _
      have data := (chain.mem_columns_iff_within_side checked).mp (chain.mem_columns.mpr ⟨k,owns⟩)
      have under := hq ▸ data.2.1
      exact spanParity_of_lower_component_of_top_final_ray lower under stations checked drawn whole marks maximal smallerParity
    obtain ⟨runs,valid,embed,deleted,read,_,_,_⟩ :=
      exists_scaled_top_final_ray_clip_preserving_components whole marks maximal
    let short := RayDiagram.word runs
    have len : long.length = short.length + 1 := by
      change long = short ++ [_] at read
      rw [read,List.length_append,List.length_singleton]
    let j : Fin long.length := ⟨short.length, by omega⟩
    have atLast : j.succ = g := Fin.ext (show short.length + 1 = long.length from len.symm)
    obtain ⟨left,right⟩ := cut.span_edges_of_final_ray order injective checked
      (j := j) atLast (last_written_ray read j rfl)
    obtain ⟨phase,alternates,ends⟩ := blocks.phase_and_end_ports_of_span_parities stations checked top
      gm (fun _ => highest) cut chain left right parity
    have span := Segment.spanSidesOpposite_of_endpoint_span stations checked left right
    have opposite {j k : Fin long.length} (jc : blocks.index j.castSucc ≠ blocks.index j.succ)
        (kc : blocks.index k.castSucc ≠ blocks.index k.succ)
        (enter : blocks.index (rightTunnelColumn long j) = i)
        (exit : blocks.index (leftTunnelColumn long k) = i) : j.val % 2 ≠ k.val % 2 := by
      have ne := span (markerPoint j) (markerPoint k)
        (((blocks.span_edges_at_interfaces checked top gm highest jc).1 enter).symm)
        (((blocks.span_edges_at_interfaces checked top gm highest kc).2 exit).symm)
      change (j.val + 1) % 2 ≠ (k.val + 1) % 2 at ne
      omega
    exact blocks.hasCheckedComponentOrder_of_uncovered_terminal_ray stations checked top
      ⟨pre,r,keep,m,drawn,marks,cut,gm,(fun _ => highest),n,phase,chain,alternates,ends,@opposite⟩ smaller
  · apply blocks.hasCheckedComponentOrder_of_no_retained_cuts order injective stations checked top
    intro j both
    by_cases first : j.castSucc = g
    · exact existsLower ⟨j.succ,both.2,fun second => Fin.castSucc_lt_succ.ne (first.trans second.symm)⟩
    · exact existsLower ⟨j.castSucc,both.1,first⟩

/-- Data for reassembling a covered terminal gap after its last ray is
removed. Its lower children get their orders from the shorter word. -/
structure Blocks.CoveredTerminalRayCeiling {word : List Junction} {x : WordPoint word → Nat}
    {first : Bool} (blocks : Blocks first x) {height : RunIndex word → Nat}
    (i : Fin (blocks.boundaries + 1)) (order : WordDrawingOrder x height)
    (injective : Function.Injective height) where
  prefixRuns : List Run
  last : Run
  retained : List RayMatching.Mark
  mark : RayMatching.Mark
  drawing : drawWord x height = prefixRuns ++ [last]
  marks : last.marks = retained ++ [mark]
  contacts : Nat
  chain : CoveredCeilingChain order injective (Fin.last word.length) contacts
  covered : GapCovered x height (Fin.last word.length)
  columns : blocks.columns i = insert (Fin.last word.length) chain.lowerColumns
  opposite : ∀ j k : Fin contacts, j.val + 1 = k.val →
    (chain.ray j).val.val % 2 ≠ (chain.ray k).val.val % 2
  exterior : blocks.LowerPortsSpan chain i

/-- The covered terminal gap reassembles from child orders for the
strictly shorter word obtained by deleting its last ray. -/
theorem Blocks.hasCheckedComponentOrder_of_covered_terminal_ray
    {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
    {first : Bool} (blocks : Blocks first x) {i : Fin (blocks.boundaries + 1)}
    {order : WordDrawingOrder x height} {injective : Function.Injective height}
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true)
    (top : ∀ a b : Gap word, blocks.index a = blocks.index b ↔
      topComponent checked (gapSegment order injective a) = topComponent checked (gapSegment order injective b))
    (shape : blocks.CoveredTerminalRayCeiling i order injective)
    (smaller : ∀ short : List Junction, short.length < word.length → CheckedComponentOrders short) :
    blocks.HasCheckedComponentOrder order injective i := by
  obtain ⟨pre,r,keep,m,drawn,marks,n,chain,covered,columns,opposite,exterior⟩ := shape
  have read := (word_drawWord_of_order order).symm.trans (congrArg RayDiagram.word drawn)
  subst word
  let long := RayDiagram.word (pre ++ [r])
  let ceiling := Fin.last long.length
  have gm : ceiling ∈ blocks.columns i := columns.symm ▸ Finset.mem_insert_self _ _
  have highest {q : Gap long} (qm : q ∈ blocks.columns i) (ne : q ≠ ceiling) :
      height (gapRun long q) < height (gapRun long ceiling) := by
    have mem := (Finset.mem_insert.mp (columns ▸ qm)).resolve_left ne
    have h := ((chain.mem_lowerColumns_iff_within checked).mp mem).1
    simpa only [Segment.height, gapSegment_height] using h
  have whole : check (pre ++ [r]) = true := drawn ▸ checked
  have maximal := final_gap_isTop blocks checked top drawn rfl gm (fun _ => highest)
  obtain ⟨children⟩ := chain.exists_child_orders_of_top_final_ray stations checked drawn whole
    marks maximal opposite smaller
  have noCut (j : Fin long.length) : ¬ IncidentCut chain.lowerColumns ceiling j :=
    no_lower_cut_at_final_ray (pre := pre) marks height chain.lowerColumns
      (fun p pm => by simpa only [Segment.height, gapSegment_height] using
        ((chain.mem_lowerColumns_iff_within checked).mp pm).1) j
  exact blocks.hasCheckedComponentOrder_of_spanning_covered_ceiling top
    ⟨ceiling,n,chain,covered,columns,opposite,fun j incident => (noCut j incident).elim,exterior,children⟩

/-- Spanning interior gaps fix the relative sides of successive contacts.
Cut-free end children supply the spanning lower exterior ports. -/
def Blocks.CoveredTerminalRayCeiling.of_spanning_children
    {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
    {first : Bool} (blocks : Blocks first x) {i : Fin (blocks.boundaries + 1)}
    {order : WordDrawingOrder x height} {injective : Function.Injective height}
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true)
    {pre : List Run} {r : Run} {keep : List RayMatching.Mark} {m : RayMatching.Mark}
    (drawn : drawWord x height = pre ++ [r]) (marks : r.marks = keep ++ [m])
    {n : Nat} (chain : CoveredCeilingChain order injective (Fin.last word.length) n)
    (covered : GapCovered x height (Fin.last word.length))
    (columns : blocks.columns i = insert (Fin.last word.length) chain.lowerColumns)
    (contacts : 0 < n)
    (interior : ∀ k : Fin (n + 1), 0 < k.val → k.val < n → ∃ p, chain.Spans k p)
    (noEndCuts : ∀ k : Fin (n + 1), (k = 0 ∨ k = Fin.last n) →
      ∀ j : Fin word.length, ¬ (chain.Owns k j.castSucc ∧ chain.Owns k j.succ))
    (exterior : blocks.LowerPortsNonterminal chain i) :
    blocks.CoveredTerminalRayCeiling i order injective where
  prefixRuns := pre
  last := r
  retained := keep
  mark := m
  drawing := drawn
  marks := marks
  contacts := n
  chain := chain
  covered := covered
  columns := columns
  opposite := chain.opposite_contacts_of_spanning_children stations checked (by
    intro j k next
    have bound : j.succ.val < n := by change j.val + 1 < n; rw [next]; exact k.isLt
    obtain ⟨p, _, lo, hi⟩ := interior j.succ (Nat.succ_pos j.val) bound
    exact ⟨p, lo, hi⟩)
  exterior := blocks.lowerPortsSpan_of_no_retained_end_cuts chain stations checked
    columns contacts noEndCuts exterior

/-- A marked final gap is assembled from shorter checked words in
both the covered and uncovered cases. -/
theorem Blocks.hasCheckedComponentOrder_of_marked_final_gap
    {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
    {first : Bool} (blocks : Blocks first x) {i : Fin (blocks.boundaries + 1)}
    {order : WordDrawingOrder x height} {injective : Function.Injective height}
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true)
    (top : ∀ a b : Gap word, blocks.index a = blocks.index b ↔
      topComponent checked (gapSegment order injective a) = topComponent checked (gapSegment order injective b))
    {pre : List Run} {r : Run} {keep : List RayMatching.Mark} {m : RayMatching.Mark}
    (drawn : drawWord x height = pre ++ [r]) (marks : r.marks = keep ++ [m])
    (gm : Fin.last word.length ∈ blocks.columns i)
    (highest : ∀ {p}, p ∈ blocks.columns i → p ≠ Fin.last word.length →
      height (gapRun word p) < height (gapRun word (Fin.last word.length)))
    (smaller : ∀ w : List Junction, w.length < word.length → CheckedComponentOrders w)
    (smallerParity : ∀ w : List Junction, w.length < word.length → CheckedSpanSides w) :
    blocks.HasCheckedComponentOrder order injective i := by
  have read := (word_drawWord_of_order order).symm.trans (congrArg RayDiagram.word drawn)
  subst word
  by_cases covered : GapCovered x height (Fin.last _)
  · obtain ⟨_, ⟨chain⟩⟩ := exists_covered_ceiling_chain order injective stations checked covered
    have columns := blocks.columns_eq_insert_lowerColumns chain checked top gm (@highest)
    exact (blocks.hasCheckedComponentOrder_of_covered_terminal_ray_of_smaller_span_parities
      stations checked top drawn marks chain columns covered smaller smallerParity).1
  · exact blocks.hasCheckedComponentOrder_of_uncovered_final_ray_of_smaller_span_parities
      stations checked top drawn marks gm highest covered smaller smallerParity

/-- If a covered final turn attaches at a child root whose other end
is a ray inside the ceiling, the attachment uses that end child's
exposed side. -/
theorem _root_.MapFolding.RayFaceAccounting.CoveredCeilingChain.final_turn_port_of_previous_ray
    {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
    {order : WordDrawingOrder x height} {injective : Function.Injective height} {n : Nat}
    (chain : CoveredCeilingChain order injective (Fin.last word.length) n)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true)
    (opposite : ∀ a b : Fin n, a.val + 1 = b.val →
      (chain.ray a).val.val % 2 ≠ (chain.ray b).val.val % 2)
    {j k : Fin word.length} (last : j.succ = Fin.last word.length) (turn : (word.get j).switchWalls = false)
    (before : k.succ = j.castSucc) (ray : (word.get k).switchWalls = true)
    (pass : InGap x (markerPoint k) (Fin.last word.length))
    {t : Fin (n + 1)} (root : gapSegment order injective j.castSucc = (chain.component t).val.val.ofBelowHeight) :
    (chain.Owns 0 j.castSucc ∧ j.val % 2 = (chain.phase + 1) % 2) ∨
    (chain.Owns (Fin.last n) j.castSucc ∧ j.val % 2 = (chain.phase + n) % 2) := by
  let g := Fin.last word.length
  let p := j.castSucc
  have seen := visible_to_ceiling_of_ray_at_lower_root order injective stations ray
    (Or.inr before.symm) pass (chain.component t).val root
  let contact := chain.ray.symm ⟨k,seen⟩
  have atK : (chain.ray contact).val = k := congrArg Subtype.val (chain.ray.apply_symm_apply _)
  have own : chain.Owns t p := by
    change (gapSegment order injective p).Within (chain.component t).val.val.ofBelowHeight
    rw [show gapSegment order injective p = _ from root]
    exact Within.refl _
  have point : g.castSucc = markerPoint j := Fin.ext (congrArg Fin.val last).symm
  have flip := travel_reverses_at_turn turn
  change goingRight word j.succ.val = !goingRight word p.val at flip
  rw [last] at flip
  change goingRight word g.val = !goingRight word p.val at flip
  have rayDir : goingRight word k.val = goingRight word p.val := by
    change goingRight word k.castSucc.val = goingRight word j.castSucc.val
    rw [← before]
    exact congrArg (fun w : RunIndex word => w.val % 2 == 0) (ray_same_run k ray)
  have step : k.val + 1 = j.val := congrArg Fin.val before
  have phase := chain.contact_parity opposite contact
  rw [atK] at phase
  have ends := chain.owner_at_ceiling_end checked own
  cases dir : goingRight word g.val
  · have prior : goingRight word p.val = true := by
      rw [dir] at flip
      cases heading : goingRight word p.val <;> simp [heading] at flip ⊢
    have equal : x (gapRight word p) = x (gapRight word g) := by
      simp only [gapRight,prior,dir,ite_true,ite_false,Bool.false_eq_true,point]
      rfl
    have atEnd := ends.2 equal.ge
    have col : rightTunnelColumn word k = p := by
      rw [rightTunnelColumn,rayDir.trans prior,ite_eq_left rfl]
      exact before
    have picked := chain.rightPort contact
    rw [atK,col] at picked
    have loc := chain.owns_unique checked picked (atEnd ▸ own : chain.Owns (Fin.last n) p)
    have index : contact.val + 1 = n := congrArg Fin.val loc
    exact Or.inr ⟨atEnd ▸ own,by omega⟩
  · have prior : goingRight word p.val = false := by
      rw [dir] at flip
      cases heading : goingRight word p.val <;> simp [heading] at flip ⊢
    have equal : x (gapLeft word p) = x (gapLeft word g) := by
      simp only [gapLeft,prior,dir,ite_true,ite_false,Bool.false_eq_true,point]
      rfl
    have atEnd := ends.1 equal.le
    have col : leftTunnelColumn word k = p := by
      rw [leftTunnelColumn,rayDir.trans prior,ite_eq_right Bool.false_ne_true]
      exact before
    have picked := chain.leftPort contact
    rw [atK,col] at picked
    have loc := chain.owns_unique checked picked (atEnd ▸ own : chain.Owns 0 p)
    have index : contact.val = 0 := congrArg Fin.val loc
    exact Or.inl ⟨atEnd ▸ own,by omega⟩

section

variable {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
variable {order : WordDrawingOrder x height} {injective : Function.Injective height}
variable {g : Gap word} {m : Nat}
variable (chain : CoveredCeilingChain order injective g m)

/-- Consecutive child spans cover every point between the two outer
ends of the chain. -/
private theorem _root_.MapFolding.RayFaceAccounting.CoveredCeilingChain.exists_child_covering_of_between_ends {t : Nat}
    (lo : (chain.component 0).val.val.spanLeft ≤ t)
    (hi : t < (chain.component (Fin.last m)).val.val.spanRight) :
    ∃ k, (chain.component k).val.val.spanLeft ≤ t ∧ t < (chain.component k).val.val.spanRight := by
  let reach (i : Nat) := ∃ h : i < m + 1, t < (chain.component ⟨i, h⟩).val.val.spanRight
  have last : ∃ i, reach i := ⟨m, Nat.lt_succ_self _, hi⟩
  classical
  let i := Nat.find last
  obtain ⟨bound, right⟩ := Nat.find_spec last
  have left : (chain.component ⟨i, bound⟩).val.val.spanLeft ≤ t := by
    by_cases empty : i = 0
    · have eq : (⟨i, bound⟩ : Fin (m + 1)) = 0 := Fin.ext empty
      rw [eq]
      exact lo
    have pred : i - 1 < m := by omega
    let k : Fin m := ⟨i - 1, pred⟩
    have earlier : ¬ reach (i - 1) := Nat.find_min last (by change i - 1 < i; omega)
    have endLe : (chain.component k.castSucc).val.val.spanRight ≤ t :=
      Nat.le_of_not_gt (fun h => earlier ⟨by omega, h⟩)
    have same : k.succ = ⟨i, bound⟩ := Fin.ext (by change i - 1 + 1 = i; omega)
    rw [← same, chain.rightStart k, ← chain.leftEnd k]
    exact endLe
  exact ⟨⟨i, bound⟩, left, right⟩

/-- An uncovered ceiling with one chain of lower components overhangs
that chain at one or both of its ends. -/
private theorem _root_.MapFolding.RayFaceAccounting.CoveredCeilingChain.gapCovered_of_inside_chain_ends
    (lo : (chain.component 0).val.val.spanLeft ≤ x (gapLeft word g))
    (hi : x (gapRight word g) ≤ (chain.component (Fin.last m)).val.val.spanRight) :
    GapCovered x height g := by
  intro p before after
  obtain ⟨k, left, right⟩ := RayFaceAccounting.CoveredCeilingChain.exists_child_covering_of_between_ends chain
    (lo.trans before) (after.trans_le hi)
  obtain ⟨s, _, atLeft, atRight⟩ := (chain.component k).val.val.spans_are_covered left right
  obtain ⟨q, root⟩ := (gapSegment_bijective order injective).2 s.ofBelowHeight
  have low : s.ofBelowHeight.height < (gapSegment order injective g).height :=
    (mem_belowHeight.mp s.runMem).2
  have lower := congrArg Segment.left root
  have upper := congrArg Segment.right root
  obtain ⟨runLeft, runRight⟩ := Horizontal.gap_in_run_span_of_gaps order.gaps q
  have below := root.symm ▸ low
  refine ⟨q, ?_, runLeft.trans (lower.trans_le atLeft), atRight.trans_le (upper.symm.le.trans runRight)⟩
  simpa only [Segment.height, gapSegment_height] using below

/-- The span of a contacting lower component lies inside the span of
the ceiling's full component, including when the ceiling overhangs. -/
private theorem _root_.MapFolding.RayFaceAccounting.CoveredCeilingChain.child_within_ceiling_of_check
    (checked : check (drawWord x height) = true) (k : Fin (m + 1)) :
    (chain.component k).val.val.ofBelowHeight.Within (gapSegment order injective g) := by
  obtain ⟨p, eq⟩ := (gapSegment_bijective order injective).2 (chain.component k).val.val.ofBelowHeight
  have own : chain.Owns k p := by
    change (gapSegment order injective p).Within (chain.component k).val.val.ofBelowHeight
    rw [eq]
    exact Within.refl _
  exact eq ▸ ((chain.mem_lowerColumns_iff_within checked).mp (chain.mem_lowerColumns.mpr ⟨_, own⟩)).2

private def NeedsStart : Prop :=
  m = 0 ∨ (chain.component 0).val.val.spanLeft ≤ x (gapLeft word g)

private def NeedsFinish : Prop :=
  m = 0 ∨ x (gapRight word g) ≤ (chain.component (Fin.last m)).val.val.spanRight

private theorem even_contacts_of_both_ends (checked : check (drawWord x height) = true)
    (left : NeedsStart chain) (right : NeedsFinish chain) : m % 2 = 0 := by
  rcases left with empty | left
  · rw [empty]
  rcases right with empty | right
  · rw [empty]
  exact chain.even_contacts checked
    (RayFaceAccounting.CoveredCeilingChain.gapCovered_of_inside_chain_ends chain left right)

private theorem exists_order_with_needed_ends (first : Bool)
    (checked : check (drawWord x height) = true) :
    Nonempty (RayChain.EndOrder m (chain.advance first) (NeedsStart chain) (NeedsFinish chain)) := by
  by_cases empty : m = 0
  · obtain ⟨strip⟩ := chain.exists_order_of_no_contacts first empty
    exact ⟨strip.withEndRequirements _ _⟩
  by_cases left : NeedsStart chain
  · by_cases right : NeedsFinish chain
    · obtain ⟨strip⟩ := chain.exists_order first checked
        (RayFaceAccounting.CoveredCeilingChain.gapCovered_of_inside_chain_ends chain
          (left.resolve_left empty) (right.resolve_left empty))
      exact ⟨strip.withEndRequirements _ _⟩
    · obtain ⟨strip⟩ := RayChain.exists_order_with_start_exposed
        (first ^^ decide (chain.phase % 2 = 1)) (List.ofFn chain.color)
      rw [List.length_ofFn] at strip
      exact ⟨strip.weaken (fun _ => trivial) (fun h => (right h).elim)⟩
  · obtain ⟨strip⟩ := RayChain.exists_order_with_finish_exposed
      (first ^^ decide (chain.phase % 2 = 1)) (List.ofFn chain.color)
    rw [List.length_ofFn] at strip
    exact ⟨strip.weaken (fun h => (left h).elim) (fun _ => trivial)⟩

end

private theorem turn_ports_at_needed_ends
    {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
    {order : WordDrawingOrder x height} {injective : Function.Injective height} {g : Gap word} {m : Nat}
    (chain : CoveredCeilingChain order injective g m)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true)
    (parity : ∀ t, (chain.component t).val.val.ofBelowHeight.SpanSidesOpposite)
    {j : Fin word.length} (incident : IncidentCut chain.lowerColumns g j) :
    (NeedsStart chain ∧ chain.Owns 0 (portColumn g j) ∧ j.val % 2 = (chain.phase + 1) % 2) ∨
    (NeedsFinish chain ∧ chain.Owns (Fin.last m) (portColumn g j) ∧ j.val % 2 = (chain.phase + m) % 2) := by
  let p := portColumn g j
  have pm := port_mem incident
  obtain ⟨t,own⟩ := chain.mem_lowerColumns.mp pm
  by_cases empty : m = 0
  · have owner (u : Fin (m + 1)) : t = u := Fin.ext (by have := t.isLt; have := u.isLt; omega)
    by_cases page : j.val % 2 = (chain.phase + 1) % 2
    · exact Or.inl ⟨Or.inl empty, owner 0 ▸ own, page⟩
    · exact Or.inr ⟨Or.inl empty, owner (Fin.last m) ▸ own, by simp only [empty,Nat.add_zero]; omega⟩
  let pos := Nat.pos_of_ne_zero empty
  let first : Fin m := ⟨0,pos⟩
  let last : Fin m := ⟨m - 1,by omega⟩
  have lastChild : last.succ = Fin.last m := Fin.ext (by change m - 1 + 1 = m; omega)
  have opposite := chain.opposite_contacts_of_child_span_parity parity
  have atG : GapIncident g j := (incident.imp And.left And.left).imp Eq.symm Eq.symm
  rcases chain.incident_turn_port_at_end stations checked incident with
    ⟨owner, atLeft, pLeft⟩ | ⟨owner, atRight, pRight⟩
  · let child := (chain.component 0).val
    have contact : child.val.spanRight = x (markerPoint (chain.ray first).val) :=
      chain.leftEnd first
    have seen := (chain.ray first).property.2.1
    have left := (span_bounds owner).1
    rw [(spans_ofBelowHeight _).1] at left
    have need : NeedsStart chain := Or.inr (left.trans_eq (pLeft.trans atLeft))
    have phase := child_side_phase_at_boundary checked child false
      ⟨need.resolve_left empty,seen.1.trans_eq contact.symm,contact.trans_le seen.2.le⟩
      (parity 0) _ contact.symm
    change ((chain.ray first).val.val + 2) % 2 = rightEndParity word g at phase
    have alternates := chain.contact_parity opposite first
    change (chain.ray first).val.val % 2 = (chain.phase + 0) % 2 at alternates
    have jSide : rightEndParity word g ≠ j.val % 2 := by
      intro eq
      have rightPoint := (right_end_iff_parity atG).mpr eq
      exact (order.gaps g).ne (atLeft.symm.trans (congrArg x rightPoint).symm)
    exact Or.inl ⟨need, owner, by omega⟩
  · have rightPoint : gapRight word g = markerPoint j := by
      rcases incident_end atG with left | right
      · exact ((order.gaps g).ne ((congrArg x left).trans atRight)).elim
      · exact right
    let child := (chain.component (Fin.last m)).val
    have contact : child.val.spanLeft = x (markerPoint (chain.ray last).val) := by
      change (chain.component (Fin.last m)).val.val.spanLeft = _
      rw [← lastChild]
      exact chain.rightStart last
    have seen := (chain.ray last).property.2.1
    obtain ⟨s,atRightSpan⟩ := span_right_word_point order injective child.val.ofBelowHeight
    have right := (span_bounds owner).2
    rw [(spans_ofBelowHeight _).2] at right
    have need : NeedsFinish chain := Or.inr ((pRight.trans atRight).symm.trans_le right)
    have phase := child_side_phase_at_boundary checked child true
      ⟨seen.1.le.trans_eq contact.symm,contact.trans_lt seen.2,need.resolve_left empty⟩
      (parity (Fin.last m)) s (atRightSpan.trans (spans_ofBelowHeight child.val).2)
    have different := parity (Fin.last m) (markerPoint (chain.ray last).val) s
      (contact.symm.trans (spans_ofBelowHeight child.val).1.symm) atRightSpan
    have alternates := chain.contact_parity opposite last
    change (chain.ray last).val.val % 2 = (chain.phase + (m - 1)) % 2 at alternates
    change ((chain.ray last).val.val + 1) % 2 ≠ s.val % 2 at different
    have jSide := (right_end_iff_parity atG).mp rightPoint
    exact Or.inr ⟨need, owner, by omega⟩

/-- Child span parities locate both attaching turns of a covered
ceiling on the exposed pages of its end children. -/
theorem _root_.MapFolding.RayFaceAccounting.CoveredCeilingChain.turn_ports_use_exposed_ends_of_child_span_parity
    {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
    {order : WordDrawingOrder x height} {injective : Function.Injective height} {g : Gap word} {m : Nat}
    (chain : CoveredCeilingChain order injective g m)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true)
    (_covered : GapCovered x height g)
    (parity : ∀ t, (chain.component t).val.val.ofBelowHeight.SpanSidesOpposite)
    {j : Fin word.length} (incident : IncidentCut chain.lowerColumns g j) :
    (chain.Owns 0 (portColumn g j) ∧ j.val % 2 = (chain.phase + 1) % 2) ∨
    (chain.Owns (Fin.last m) (portColumn g j) ∧ j.val % 2 = (chain.phase + m) % 2) :=
  (turn_ports_at_needed_ends chain stations checked parity incident).imp And.right And.right

/-- A component order can expose the walls of an attaching gap when
the gap is the root or no retained cut uses the attaching side. -/
def AttachingGapCanBeExposed
    {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
    (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (p : Gap word) (root : Segment (drawWord x height)) (side : Nat) : Prop :=
  gapSegment order injective p = root ∨ ∀ j : Fin word.length,
    (gapSegment order injective j.castSucc).Within root →
    (gapSegment order injective j.succ).Within root → j.val % 2 ≠ side

/-- Assemble a checked covered ceiling from its child orders. An exterior
port on a turn's page only needs to fit inside the attaching port in the
order of their common child. -/
theorem Blocks.hasCheckedComponentOrder_of_covered_ceiling_with_compatible_ports
    {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
    {first : Bool} (blocks : Blocks first x) {i : Fin (blocks.boundaries + 1)}
    {order : WordDrawingOrder x height} {injective : Function.Injective height}
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true)
    (top : ∀ a b : Gap word, blocks.index a = blocks.index b ↔
      topComponent checked (gapSegment order injective a) = topComponent checked (gapSegment order injective b))
    {g : Gap word} {m : Nat} (chain : CoveredCeilingChain order injective g m)
    (columns : blocks.columns i = insert g chain.lowerColumns)
    (covered : GapCovered x height g)
    (parity : ∀ t, (chain.component t).val.val.ofBelowHeight.SpanSidesOpposite)
    (children : ∀ t, (chain.partition first stations checked
      (chain.opposite_contacts_of_child_span_parity parity)).ChildOrder height t)
    (fits : ∀ (t : Fin (m + 1)) {j k : Fin word.length} {p : Gap word},
      blocks.index k.castSucc ≠ blocks.index k.succ → GapIncident p k →
      IncidentCut chain.lowerColumns g j → j.val % 2 = k.val % 2 →
      chain.Owns t p → chain.Owns t (portColumn g j) → p ≠ portColumn g j →
      InsideTunnel (coordinateInterval (children t).order.coord p)
        (coordinateInterval (children t).order.coord (portColumn g j))) :
    blocks.HasCheckedComponentOrder order injective i := by
  let opposite := chain.opposite_contacts_of_child_span_parity parity
  let partition := chain.partition first stations checked opposite
  have owns (t) (p : Gap word) : p ∈ partition.part t ↔ chain.Owns t p :=
    chain.mem_partition_part stations checked opposite
  have gm : g ∈ blocks.columns i := columns.symm ▸ Finset.mem_insert_self _ _
  have highest {q : Gap word} (qm : q ∈ blocks.columns i) (ne : q ≠ g) :
      height (gapRun word q) < height (gapRun word g) := by
    have low := (chain.mem_lowerColumns_iff_within checked).mp
      ((Finset.mem_insert.mp (columns ▸ qm)).resolve_left ne)
    simpa only [Segment.height,gapSegment_height] using low.1
  let ports : Set (Nat × Wall word.length) := {w | ∃ c : Fin word.length,
    blocks.index c.castSucc ≠ blocks.index c.succ ∧ GapIncident w.2.2 c ∧
      w.2.2 ∈ insert g chain.lowerColumns ∧ c.val % 2 = w.1}
  have turnEnds (c : Fin word.length) (inc : IncidentCut chain.lowerColumns g c) :=
    chain.turn_ports_use_exposed_ends_of_child_span_parity stations checked covered parity inc
  have used {page p} (req : (page,p) ∈ ports) : p.2 ∈ insert g chain.lowerColumns := by
    obtain ⟨_,_,_,mem,_⟩ := req
    exact mem
  have exteriorEnds {page p} (req : (page,p) ∈ ports) (mem : p.2 ∈ chain.lowerColumns) :
      (chain.Owns 0 p.2 ∧ page = (chain.phase + 1) % 2 ∧ (children 0).order.Exposed page p) ∨
      (chain.Owns (Fin.last m) p.2 ∧ page = (chain.phase + m) % 2 ∧
        (children (Fin.last m)).order.Exposed page p) := by
    obtain ⟨c,cross,inc,_,rfl⟩ := req
    have free {t : Fin (m + 1)} (own : chain.Owns t p.2) : (children t).order.Exposed (c.val % 2) p := by
      apply (children t).exposed c _ ((owns _ _).mpr own) inc p.1
      intro kept
      have member {q} (qm : q ∈ partition.part t) : q ∈ blocks.columns i :=
        columns.symm ▸ Finset.mem_insert_of_mem (partition.mem_part.mp qm).1
      exact cross ((blocks.mem_columns.mp (member kept.1)).symm.trans (blocks.mem_columns.mp (member kept.2)))
    rcases blocks.covered_exterior_port_uses_end_child chain checked covered top columns parity cross inc mem
      with ⟨own,page⟩ | ⟨own,page⟩
    · exact Or.inl ⟨own,page,free own⟩
    · exact Or.inr ⟨own,page,free own⟩
  have compatible {page p} (req : (page,p) ∈ ports) (mem : p.2 ∈ chain.lowerColumns)
      (c : Fin word.length) (inc : IncidentCut chain.lowerColumns g c) (same : c.val % 2 = page) :
      ∃ t, chain.Owns t p.2 ∧ chain.Owns t (portColumn g c) ∧
        (children t).order.coord (false,portColumn g c) ≤ (children t).order.coord p ∧
        (children t).order.coord p ≤ (children t).order.coord (true,portColumn g c) := by
    have bounds (t : Fin (m + 1)) (own : chain.Owns t p.2) (attach : chain.Owns t (portColumn g c)) :
        (children t).order.coord (false,portColumn g c) ≤ (children t).order.coord p ∧
          (children t).order.coord p ≤ (children t).order.coord (true,portColumn g c) := by
      have pMem := (owns _ _).mpr own
      have attachMem := (owns _ _).mpr attach
      by_cases eq : p.2 = portColumn g c
      · rcases p with ⟨a,q⟩
        change q = _ at eq
        subst q
        have ordered := (children t).order.ordered _ attachMem
        cases a
        · exact ⟨le_rfl,ordered.le⟩
        · exact ⟨ordered.le,le_rfl⟩
      · obtain ⟨k,cross,port,_,pageEq⟩ := req
        have inside := fits t cross port inc (same.trans pageEq.symm) own attach eq
        have ordered := (children t).order.ordered _ pMem
        rcases p with ⟨a,q⟩
        cases a
        · exact ⟨inside.1.le,(ordered.trans inside.2).le⟩
        · exact ⟨(inside.1.trans ordered).le,inside.2.le⟩
    have even := chain.even_contacts checked covered
    rcases exteriorEnds req mem with ⟨e,h,_⟩ | ⟨e,h,_⟩
      <;> rcases turnEnds c inc with ⟨turnOwn,t⟩ | ⟨turnOwn,t⟩
    · exact ⟨0,e,turnOwn,bounds 0 e turnOwn⟩
    · omega
    · omega
    · exact ⟨Fin.last m,e,turnOwn,bounds (Fin.last m) e turnOwn⟩
  obtain ⟨out,nested,exposed,enclosed⟩ :=
    chain.exists_wall_order_with_outermost_ceiling stations checked covered opposite children turnEnds
      ports (fun {_ _} => used) (fun {_ _} => exteriorEnds) (fun {_ _} => compatible)
  let walls : PartialWallOrder first word.get (blocks.columns i) := columns.symm ▸ out
  have outCoord : walls.coord = out.coord := by
    generalize blocks.columns i = dest at columns walls
    subst dest
    rfl
  have outFree (side : Nat) (p : Wall word.length) : walls.Exposed side p ↔ out.Exposed side p := by
    generalize blocks.columns i = dest at columns walls
    subst dest
    rfl
  let result : blocks.LocalWallOrder height i := ⟨walls,by
    intro p q pm qm overlaps levels
    rw [outCoord]
    exact nested (columns ▸ pm) (columns ▸ qm) overlaps levels,by
    intro c cross p inc pm a
    exact (outFree _ _).mpr (exposed _ _ ⟨c,cross,inc,columns ▸ pm,rfl⟩)⟩
  apply blocks.hasCheckedComponentOrder_of_outermost top gm (@highest) result
  · intro p pm ne
    change InsideTunnel (coordinateInterval walls.coord p) (coordinateInterval walls.coord g)
    rw [outCoord]
    exact enclosed p ((Finset.mem_insert.mp (columns ▸ pm)).resolve_left ne)
  · intro a b ca cb entrance exit same
    have span := chain.spanSidesOpposite_of_children checked covered parity (markerPoint a) (markerPoint b)
      (((blocks.span_edges_at_interfaces checked top gm highest ca).1 entrance).symm)
      (((blocks.span_edges_at_interfaces checked top gm highest cb).2 exit).symm)
    change (a.val + 1) % 2 ≠ (b.val + 1) % 2 at span
    omega

/-- Exterior rays aligned with the ceiling edges need no port
comparisons with the attaching turns. -/
theorem Blocks.hasCheckedComponentOrder_of_aligned_covered_ceiling_with_child_orders
    {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
    {first : Bool} (blocks : Blocks first x) {i : Fin (blocks.boundaries + 1)}
    {order : WordDrawingOrder x height} {injective : Function.Injective height}
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true)
    (top : ∀ a b : Gap word, blocks.index a = blocks.index b ↔
      topComponent checked (gapSegment order injective a) = topComponent checked (gapSegment order injective b))
    {g : Gap word} {m : Nat} (chain : CoveredCeilingChain order injective g m)
    (columns : blocks.columns i = insert g chain.lowerColumns)
    (covered : GapCovered x height g)
    (parity : ∀ t, (chain.component t).val.val.ofBelowHeight.SpanSidesOpposite)
    (children : ∀ t, (chain.partition first stations checked
      (chain.opposite_contacts_of_child_span_parity parity)).ChildOrder height t)
    (aligned : ∀ {j : Fin word.length} {p : Gap word},
      blocks.index j.castSucc ≠ blocks.index j.succ → GapIncident p j → p ∈ chain.lowerColumns →
        x (markerPoint j) = x (gapLeft word g) ∨ x (markerPoint j) = x (gapRight word g)) :
    blocks.HasCheckedComponentOrder order injective i := by
  apply blocks.hasCheckedComponentOrder_of_covered_ceiling_with_compatible_ports stations checked top
    chain columns covered parity children
  intro t j k p cross port incident same own _ _
  have low {q : Gap word} (mem : q ∈ chain.lowerColumns) :
      height (gapRun word q) < height (gapRun word g) := by
    obtain ⟨u, h⟩ := chain.mem_lowerColumns.mp mem
    exact ((chain.owns_iff_span_overlap checked).mp h).1
  have noRay : (word.get j).switchWalls = false := by
    apply Bool.eq_false_iff.mpr
    intro ray
    have level := congrArg height (ray_same_run j ray)
    rcases incident with ⟨atCeiling, mem⟩ | ⟨atCeiling, mem⟩
    · exact (low mem).ne (level.symm.trans (congrArg (height ∘ gapRun word) atCeiling))
    · exact (low mem).ne (level.trans (congrArg (height ∘ gapRun word) atCeiling))
  have station : IsStation word (markerPoint j) := by
    change word[j.val].switchWalls = false at noRay
    cases read : word[j.val] <;> simp [Junction.switchWalls, read] at noRay <;> simp [IsStation, markerPoint, read]
  have distinct : x (markerPoint j) ≠ x (markerPoint k) := by
    intro eq
    have ray := (blocks.atBoundary k cross).1
    have isRay := (switchWalls_eq_isRay k).symm.trans ray
    exact markerPoint_not_station isRay (stations station eq ▸ station)
  have atG : GapIncident g j := (incident.imp And.left And.left).imp Eq.symm Eq.symm
  have atJ := marker_at_end_of_incident_gap (x := x) atG
  rcases atJ with atJ | atJ <;> rcases aligned cross port (chain.mem_lowerColumns.mpr ⟨t, own⟩) with atK | atK
  · exact (distinct (atJ.trans atK.symm)).elim
  · exact ((Blocks.opposite_sides_of_spanning_gap order injective stations checked atJ.symm atK.symm) same).elim
  · exact ((Blocks.opposite_sides_of_spanning_gap order injective stations checked atK.symm atJ.symm) same.symm).elim
  · exact (distinct (atJ.trans atK.symm)).elim

/-- A covered ceiling spanning its component has a checked order
when its children have only internal turns. The ceiling's span places
each child's attaching turns and the exterior rays at the needed edges. -/
theorem Blocks.hasCheckedComponentOrder_of_spanning_covered_ceiling_with_turn_children
    {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
    {first : Bool} (blocks : Blocks first x) {i : Fin (blocks.boundaries + 1)}
    {order : WordDrawingOrder x height} {injective : Function.Injective height}
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true)
    (top : ∀ a b : Gap word, blocks.index a = blocks.index b ↔
      topComponent checked (gapSegment order injective a) = topComponent checked (gapSegment order injective b))
    {g : Gap word} {m : Nat} (chain : CoveredCeilingChain order injective g m)
    (gm : g ∈ blocks.columns i)
    (highest : ∀ {q}, q ∈ blocks.columns i → q ≠ g → height (gapRun word q) < height (gapRun word g))
    (covered : GapCovered x height g)
    (spans : x (gapLeft word g) = (gapSegment order injective g).spanLeft ∧
      x (gapRight word g) = (gapSegment order injective g).spanRight)
    (onlyTurns : ∀ t (j : Fin word.length), chain.Owns t j.castSucc → chain.Owns t j.succ →
      (word.get j).switchWalls = false) :
    blocks.HasCheckedComponentOrder order injective i := by
  have columns := blocks.columns_eq_insert_lowerColumns chain checked top gm highest
  have parity (t : Fin (m + 1)) : (chain.component t).val.val.ofBelowHeight.SpanSidesOpposite := by
    obtain ⟨q,atQ⟩ := (gapSegment_bijective order injective).2 (chain.component t).val.val.ofBelowHeight
    exact atQ ▸ spanSidesOpposite_of_check order injective checked q
  let opposite := chain.opposite_contacts_of_child_span_parity parity
  have children (t : Fin (m + 1)) : Nonempty ((chain.partition first stations checked opposite).ChildOrder height t) := by
    apply chain.exists_turn_child_order_of_span_sides stations checked opposite t (parity t) (onlyTurns t)
    intro j p leaves own port turn
    have low := chain.mem_lowerColumns.mpr ⟨t, own⟩
    have pm : p ∈ blocks.columns i := columns.symm ▸ Finset.mem_insert_of_mem low
    have kept : RetainedCut (blocks.columns i) j := by
      have same := blocks.overlaps (RayStationStack.incident_gaps_overlap_of_turn order turn)
      rcases port with rfl | rfl
      · exact ⟨pm, blocks.mem_columns.mpr ((blocks.mem_columns.mp pm).trans same)⟩
      · exact ⟨blocks.mem_columns.mpr ((blocks.mem_columns.mp pm).trans same.symm), pm⟩
    have noCut : ¬ (chain.Owns t j.castSucc ∧ chain.Owns t j.succ) := fun both =>
      leaves.elim (fun h => h.2 both.2) (fun h => h.2 both.1)
    obtain ⟨inc, attached⟩ := chain.turn_incident_to_cut_free_child checked own port turn (columns ▸ kept) noCut
    have ends := chain.incident_turn_port_at_end stations checked inc
    have childEnds := chain.span_eq_child_ends checked covered
    rw [attached] at ends
    rcases ends with ⟨owner, atCeiling, edge⟩ | ⟨owner, atCeiling, edge⟩
    · have atFirst := chain.owns_unique checked own owner
      subst t
      exact ⟨fun _ => edge.trans (atCeiling.trans (spans.1.trans childEnds.1)),
        fun eq => ((order.gaps p).ne (edge.trans eq.symm)).elim⟩
    · have atLast := chain.owns_unique checked own owner
      subst t
      exact ⟨fun eq => ((order.gaps p).ne (eq.trans edge.symm)).elim,
        fun _ => edge.trans (atCeiling.trans (spans.2.trans childEnds.2))⟩
  apply blocks.hasCheckedComponentOrder_of_aligned_covered_ceiling_with_child_orders stations checked top
    chain columns covered parity (fun t => Classical.choice (children t))
  intro j p cross port mem
  have pm : p ∈ blocks.columns i := columns.symm ▸ Finset.mem_insert_of_mem mem
  have part := (blocks.mem_columns.mp pm).symm
  have options : p = rightTunnelColumn word j ∨ p = leftTunnelColumn word j := by
    cases dir : goingRight word j.val <;>
      simpa [GapIncident,rightTunnelColumn,leftTunnelColumn,dir,or_comm] using port
  obtain ⟨left,right⟩ := blocks.span_edges_at_interfaces checked top gm highest cross
  rcases options with rfl | rfl
  · exact Or.inl ((left part).symm.trans spans.1.symm)
  · exact Or.inr ((right part).symm.trans spans.2.symm)

set_option maxHeartbeats 1500000 in
/-- Reattach a covered final turn whose attaching port can be exposed.
A nonroot port needs direct overlap with the exterior ports it encloses. -/
theorem Blocks.hasCheckedComponentOrder_of_covered_final_turn_with_exposed_port
    {pre : List Run} {r : Run} {first : Bool}
    {x : WordPoint (RayDiagram.word (pre ++ [r])) → Nat}
    {height : RunIndex (RayDiagram.word (pre ++ [r])) → Nat}
    (blocks : Blocks first x) {i : Fin (blocks.boundaries + 1)}
    {order : WordDrawingOrder x height} {injective : Function.Injective height}
    (stations : ∀ {s t}, IsStation (RayDiagram.word (pre ++ [r])) s → x s = x t → s = t)
    (checked : check (drawWord x height) = true)
    (top : ∀ a b : Gap (RayDiagram.word (pre ++ [r])), blocks.index a = blocks.index b ↔
      topComponent checked (gapSegment order injective a) = topComponent checked (gapSegment order injective b))
    (drawn : drawWord x height = pre ++ [r]) (nonempty : pre ≠ []) (unmarked : r.marks = [])
    {m : Nat} (chain : CoveredCeilingChain order injective (Fin.last _) m)
    (columns : blocks.columns i = insert (Fin.last _) chain.lowerColumns)
    (covered : GapCovered x height (Fin.last _))
    {j : Fin (RayDiagram.word (pre ++ [r])).length} (last : j.succ = Fin.last _)
    (_turn : ((RayDiagram.word (pre ++ [r])).get j).switchWalls = false)
    (lower : LowerComponent (gapSegment order injective (Fin.last _)))
    (_underRoof : lower.val.ofBelowHeight.Within (gapSegment order injective (Fin.last _)))
    (attachment : (gapSegment order injective j.castSucc).Within lower.val.ofBelowHeight)
    (exposable : AttachingGapCanBeExposed order injective j.castSucc lower.val.ofBelowHeight (j.val % 2))
    (fits : gapSegment order injective j.castSucc = lower.val.ofBelowHeight ∨
      ∀ (k : Fin (RayDiagram.word (pre ++ [r])).length) (p : Gap (RayDiagram.word (pre ++ [r]))),
        blocks.index k.castSucc ≠ blocks.index k.succ → GapIncident p k →
        (gapSegment order injective p).Within lower.val.ofBelowHeight →
        k.val % 2 = j.val % 2 → p ≠ j.castSucc → GapOverlap x p j.castSucc ∧
          height (gapRun _ p) < height (gapRun _ j.castSucc))
    (orders : CheckedComponentOrders (RayDiagram.word pre)) :
    blocks.HasCheckedComponentOrder order injective i := by
  let word := RayDiagram.word (pre ++ [r])
  let g := Fin.last word.length
  let seg := gapSegment order injective
  have gm : g ∈ blocks.columns i := columns.symm ▸ Finset.mem_insert_self _ _
  have highest {q : Gap word} (qm : q ∈ blocks.columns i) (ne : q ≠ g) :
      height (gapRun word q) < height (gapRun word g) := by
    have low := (chain.mem_lowerColumns_iff_within checked).mp
      ((Finset.mem_insert.mp (columns ▸ qm)).resolve_left ne)
    simpa only [Segment.height,gapSegment_height] using low.1
  have whole : check (pre ++ [r]) = true := drawn ▸ checked
  have maximal := final_gap_isTop blocks checked top drawn rfl gm (fun _ => highest)
  have wordRead := word_snoc_unmarked pre.dropLast (pre.getLast nonempty) r unmarked
  rw [List.dropLast_append_getLast nonempty] at wordRead
  have length : word.length = (RayDiagram.word pre).length + 1 := by
    change (RayDiagram.word (pre ++ [r])).length = _
    rw [wordRead,List.length_append,List.length_singleton]
  have run := (Segment.ofColumn_first_of_final_run nonempty whole g length).1
  have lastIndex : j.val + 1 = word.length := congrArg Fin.val last
  have attachChild {t : Fin (m + 1)} (own : chain.Owns t j.castSucc) :
      chain.component t = lower := by
    by_contra ne
    have disjoint := below_top_spans_separated checked ne
    have a := span_bounds own
    have b := span_bounds attachment
    rw [(spans_ofBelowHeight _).1, (spans_ofBelowHeight _).2] at a b
    have width := (gapSegment order injective j.castSucc).nonempty checked
    rcases disjoint with before | after <;> omega
  have childUnder (t : Fin (m + 1)) : (chain.component t).val.val.ofBelowHeight.Within (seg g) := by
    obtain ⟨q,atQ⟩ := (gapSegment_bijective order injective).2 (chain.component t).val.val.ofBelowHeight
    have own : chain.Owns t q := by
      change (seg q).Within (chain.component t).val.val.ofBelowHeight
      rw [show seg q = _ from atQ]
      exact Within.refl _
    exact atQ ▸ ((chain.mem_lowerColumns_iff_within checked).mp (chain.mem_lowerColumns.mpr ⟨t,own⟩)).2
  have parity (t : Fin (m + 1)) : (chain.component t).val.val.ofBelowHeight.SpanSidesOpposite := by
    obtain ⟨q,atQ⟩ := (gapSegment_bijective order injective).2 (chain.component t).val.val.ofBelowHeight
    exact atQ ▸ spanSidesOpposite_of_check order injective checked q
  let opposite := chain.opposite_contacts_of_child_span_parity parity
  let partition := chain.partition first stations checked opposite
  have owns (t) (p : Gap word) : p ∈ partition.part t ↔ chain.Owns t p :=
    chain.mem_partition_part stations checked opposite
  have data (t : Fin (m + 1)) :
      ∃ out : partition.ChildOrder height t, ∀ p ∈ partition.part t,
        (∀ q ∈ partition.part t, q ≠ p → height (gapRun word q) < height (gapRun word p)) →
        ∀ q ∈ partition.part t, q ≠ p →
          InsideTunnel (coordinateInterval out.order.coord q) (coordinateInterval out.order.coord p) := by
    obtain ⟨p,inRoof,low,component⟩ := partition.lower_component_columns t drawn whole
      (chain.component t).val (childUnder t) (owns t)
    refine partition.exists_child_order_of_maximal_final_run_with_enclosure order injective
      drawn whole nonempty _ run (CeilingCut.maximal_unmarked_final_run unmarked _ run maximal)
      p inRoof low component (fun a am al => ?_) orders
    have atAttach : a = j.castSucc := Fin.ext (al.trans (Nat.succ.inj (lastIndex.trans length)).symm)
    subst a
    have atChild := attachChild ((owns t _).mp am)
    have index : (RayDiagram.word pre).length = j.val := Nat.succ.inj (length.symm.trans lastIndex.symm)
    rcases exposable with root | unused
    · left
      intro q qm ne
      have within : (seg q).Within (seg j.castSucc) := by
        have own : (seg q).Within (chain.component t).val.val.ofBelowHeight := (owns t q).mp qm
        rwa [atChild, ← root] at own
      have strict := lt_of_le_of_ne within.height_le
        (fun eq => ne (gapSegment_injective order injective (within.eq_of_height_eq checked eq)))
      simpa only [seg,Segment.height,gapSegment_height] using strict
    · right
      intro k kept
      rw [index]
      have left : (seg k.castSucc).Within (chain.component t).val.val.ofBelowHeight := (owns t _).mp kept.1
      have right : (seg k.succ).Within (chain.component t).val.val.ofBelowHeight := (owns t _).mp kept.2
      rw [atChild] at left right
      exact unused k left right
  choose children enclosesChild using data
  apply blocks.hasCheckedComponentOrder_of_covered_ceiling_with_compatible_ports stations checked top
    chain columns covered parity children
  intro t c k p cross port inc same own attach ne
  have notCast : c.castSucc ≠ g := fun eq => c.isLt.ne (congrArg Fin.val eq)
  have atCut : c = j := by
    rcases inc with ⟨eq,_⟩ | ⟨eq,_⟩
    · exact (notCast eq).elim
    · exact Fin.ext (Nat.succ.inj (congrArg Fin.val (eq.trans last.symm)))
  have atPort : portColumn g c = j.castSucc :=
    (ite_eq_right notCast).trans (congrArg Fin.castSucc atCut)
  have pMem := (owns _ _).mpr own
  have attachMem := (owns _ _).mpr attach
  have childEq := attachChild (atPort ▸ attach)
  rcases fits with root | direct
  · apply enclosesChild t _ attachMem _ _ pMem ne
    intro u um different
    have within : (seg u).Within (chain.component t).val.val.ofBelowHeight := (owns _ _).mp um
    rw [childEq, ← root, ← atPort] at within
    have strict := lt_of_le_of_ne within.height_le
      (fun eq => different (gapSegment_injective order injective (within.eq_of_height_eq checked eq)))
    simpa only [seg,Segment.height,gapSegment_height] using strict
  · have within : (seg p).Within lower.val.ofBelowHeight := childEq ▸ own
    have page : k.val % 2 = j.val % 2 := same.symm.trans (congrArg (fun (j : Fin word.length) => j.val % 2) atCut)
    obtain ⟨overlap, below⟩ := direct k p cross port within page (atPort ▸ ne)
    exact (children t).contains pMem attachMem (atPort.symm ▸ overlap) (atPort.symm ▸ below)

theorem Blocks.hasCheckedComponentOrder_of_covered_final_turn_at_child_root
    {pre : List Run} {r : Run} {first : Bool}
    {x : WordPoint (RayDiagram.word (pre ++ [r])) → Nat}
    {height : RunIndex (RayDiagram.word (pre ++ [r])) → Nat}
    (blocks : Blocks first x) {i : Fin (blocks.boundaries + 1)}
    {order : WordDrawingOrder x height} {injective : Function.Injective height}
    (stations : ∀ {s t}, IsStation (RayDiagram.word (pre ++ [r])) s → x s = x t → s = t)
    (checked : check (drawWord x height) = true)
    (top : ∀ a b : Gap (RayDiagram.word (pre ++ [r])), blocks.index a = blocks.index b ↔
      topComponent checked (gapSegment order injective a) = topComponent checked (gapSegment order injective b))
    (drawn : drawWord x height = pre ++ [r]) (nonempty : pre ≠ []) (unmarked : r.marks = [])
    {m : Nat} (chain : CoveredCeilingChain order injective (Fin.last _) m)
    (columns : blocks.columns i = insert (Fin.last _) chain.lowerColumns)
    (covered : GapCovered x height (Fin.last _))
    {j : Fin (RayDiagram.word (pre ++ [r])).length} (last : j.succ = Fin.last _)
    (turn : ((RayDiagram.word (pre ++ [r])).get j).switchWalls = false)
    (lower : LowerComponent (gapSegment order injective (Fin.last _)))
    (underRoof : lower.val.ofBelowHeight.Within (gapSegment order injective (Fin.last _)))
    (attachment : gapSegment order injective j.castSucc = lower.val.ofBelowHeight)
    (orders : CheckedComponentOrders (RayDiagram.word pre)) :
    blocks.HasCheckedComponentOrder order injective i :=
  blocks.hasCheckedComponentOrder_of_covered_final_turn_with_exposed_port stations checked top drawn nonempty
    unmarked chain columns covered last turn lower underRoof
    (attachment.symm ▸ Within.refl _) (Or.inl attachment) (Or.inl attachment) orders

theorem Blocks.hasCheckedComponentOrder_of_covered_final_turn_after_ray
    {pre : List Run} {r : Run} {first : Bool}
    {x : WordPoint (RayDiagram.word (pre ++ [r])) → Nat}
    {height : RunIndex (RayDiagram.word (pre ++ [r])) → Nat}
    (blocks : Blocks first x) {i : Fin (blocks.boundaries + 1)}
    {order : WordDrawingOrder x height} {injective : Function.Injective height}
    (stations : ∀ {s t}, IsStation (RayDiagram.word (pre ++ [r])) s → x s = x t → s = t)
    (checked : check (drawWord x height) = true)
    (top : ∀ a b : Gap (RayDiagram.word (pre ++ [r])), blocks.index a = blocks.index b ↔
      topComponent checked (gapSegment order injective a) = topComponent checked (gapSegment order injective b))
    (drawn : drawWord x height = pre ++ [r]) (nonempty : pre ≠ []) (unmarked : r.marks = [])
    {m : Nat} (chain : CoveredCeilingChain order injective (Fin.last _) m)
    (columns : blocks.columns i = insert (Fin.last _) chain.lowerColumns)
    (covered : GapCovered x height (Fin.last _))
    {j k : Fin (RayDiagram.word (pre ++ [r])).length} (last : j.succ = Fin.last _)
    (turn : ((RayDiagram.word (pre ++ [r])).get j).switchWalls = false)
    (_before : k.succ = j.castSucc) (_ray : ((RayDiagram.word (pre ++ [r])).get k).switchWalls = true)
    (_pass : InGap x (markerPoint k) (Fin.last _))
    (lower : LowerComponent (gapSegment order injective (Fin.last _)))
    (underRoof : lower.val.ofBelowHeight.Within (gapSegment order injective (Fin.last _)))
    (attachment : gapSegment order injective j.castSucc = lower.val.ofBelowHeight)
    (orders : CheckedComponentOrders (RayDiagram.word pre))
    (_spans : CheckedSpanSides (RayDiagram.word pre)) :
    blocks.HasCheckedComponentOrder order injective i :=
  blocks.hasCheckedComponentOrder_of_covered_final_turn_at_child_root stations checked top drawn nonempty
    unmarked chain columns covered last turn lower underRoof attachment orders

set_option maxHeartbeats 1000000 in
/-- A covered final turn with a single lower child can enclose that
child without losing its exterior ports if it attaches at the child root. -/
theorem Blocks.hasCheckedComponentOrder_of_covered_final_turn_with_one_child
    {pre : List Run} {r : Run} {first : Bool}
    {x : WordPoint (RayDiagram.word (pre ++ [r])) → Nat}
    {height : RunIndex (RayDiagram.word (pre ++ [r])) → Nat}
    (blocks : Blocks first x) {i : Fin (blocks.boundaries + 1)}
    {order : WordDrawingOrder x height} {injective : Function.Injective height}
    (stations : ∀ {s t}, IsStation (RayDiagram.word (pre ++ [r])) s → x s = x t → s = t)
    (checked : check (drawWord x height) = true)
    (top : ∀ a b : Gap (RayDiagram.word (pre ++ [r])), blocks.index a = blocks.index b ↔
      topComponent checked (gapSegment order injective a) = topComponent checked (gapSegment order injective b))
    (drawn : drawWord x height = pre ++ [r]) (nonempty : pre ≠ []) (unmarked : r.marks = [])
    (chain : CoveredCeilingChain order injective (Fin.last _) 0)
    (columns : blocks.columns i = insert (Fin.last _) chain.lowerColumns)
    (attaches : ∀ p, p.val + 1 = (RayDiagram.word (pre ++ [r])).length →
      ∀ q, chain.Owns 0 q → q ≠ p → height (gapRun _ q) < height (gapRun _ p))
    (orders : CheckedComponentOrders (RayDiagram.word pre))
    (parity : (gapSegment order injective (Fin.last _)).SpanSidesOpposite) :
    blocks.HasCheckedComponentOrder order injective i := by
  let word := RayDiagram.word (pre ++ [r])
  let g := Fin.last word.length
  let seg := gapSegment order injective
  have gm : g ∈ blocks.columns i := columns.symm ▸ Finset.mem_insert_self _ _
  have highest {q : Gap word} (qm : q ∈ blocks.columns i) (ne : q ≠ g) :
      height (gapRun word q) < height (gapRun word g) := by
    have low := (chain.mem_lowerColumns_iff_within checked).mp
      ((Finset.mem_insert.mp (columns ▸ qm)).resolve_left ne)
    simpa only [Segment.height,gapSegment_height] using low.1
  have whole : check (pre ++ [r]) = true := drawn ▸ checked
  have maximal := final_gap_isTop blocks checked top drawn rfl gm (fun _ => highest)
  have wordRead := word_snoc_unmarked pre.dropLast (pre.getLast nonempty) r unmarked
  rw [List.dropLast_append_getLast nonempty] at wordRead
  have length : word.length = (RayDiagram.word pre).length + 1 := by
    change (RayDiagram.word (pre ++ [r])).length = _
    rw [wordRead,List.length_append,List.length_singleton]
  have run := (Segment.ofColumn_first_of_final_run nonempty whole g length).1
  have opposite (j k : Fin 0) (_ : j.val + 1 = k.val) :
      (chain.ray j).val.val % 2 ≠ (chain.ray k).val.val % 2 := j.elim0
  let partition := chain.partition first stations checked opposite
  let child := (chain.component 0).val
  have own (p : Gap word) : p ∈ partition.part 0 ↔ chain.Owns 0 p :=
    chain.mem_partition_part stations checked opposite
  have lowerPart : partition.part 0 = chain.lowerColumns := by
    ext p
    rw [own,chain.mem_lowerColumns]
    refine ⟨fun h => ⟨0,h⟩,fun ⟨t,h⟩ => ?_⟩
    have eq : t = 0 := Fin.ext (by have := t.isLt; omega)
    exact eq ▸ h
  have under : child.val.ofBelowHeight.Within (seg g) := by
    obtain ⟨p,atP⟩ := (gapSegment_bijective order injective).2 child.val.ofBelowHeight
    have owns : chain.Owns 0 p := by
      change (seg p).Within child.val.ofBelowHeight
      rw [show seg p = child.val.ofBelowHeight from atP]
      exact Within.refl _
    exact atP ▸ ((chain.mem_lowerColumns_iff_within checked).mp (chain.mem_lowerColumns.mpr ⟨0,owns⟩)).2
  obtain ⟨p,underP,low,component⟩ :=
    partition.lower_component_columns 0 drawn whole child under (fun p => own p)
  have attachesInPart (p : Gap word) (pm : p ∈ partition.part 0)
      (last : p.val = (RayDiagram.word pre).length) :
      ∀ q ∈ partition.part 0, q ≠ p → height (gapRun word q) < height (gapRun word p) :=
    fun q qm ne => attaches p ((congrArg (· + 1) last).trans length.symm) q ((own q).mp qm) ne
  obtain ⟨childOrder,enclosure⟩ := partition.exists_child_order_of_maximal_final_run_with_enclosure
    order injective drawn whole nonempty _ run
    (CeilingCut.maximal_unmarked_final_run unmarked _ run maximal) p underP low component
    (fun p pm last => Or.inl (attachesInPart p pm last)) orders
  have carryCoord {a b : Finset (Gap word)} (eq : a = b) (o : PartialWallOrder first word.get a) :
      (eq ▸ o : PartialWallOrder first word.get b).coord = o.coord := by cases eq; rfl
  have carryFree {a b : Finset (Gap word)} (eq : a = b) (o : PartialWallOrder first word.get a)
      (side : Nat) (p : Wall word.length) :
      (eq ▸ o : PartialWallOrder first word.get b).Exposed side p ↔ o.Exposed side p := by cases eq; rfl
  let lower : PartialWallOrder first word.get chain.lowerColumns := lowerPart ▸ childOrder.order
  have coord : lower.coord = childOrder.order.coord := carryCoord lowerPart childOrder.order
  have free (side : Nat) (p : Wall word.length) :
      lower.Exposed side p ↔ childOrder.order.Exposed side p := carryFree lowerPart childOrder.order side p
  have lowerHeight {p : Gap word} (mem : p ∈ chain.lowerColumns) :
      height (gapRun word p) < height (gapRun word g) := by
    have low := (chain.mem_lowerColumns_iff_within checked).mp mem
    simpa only [Segment.height,gapSegment_height] using low.1
  have absent : g ∉ chain.lowerColumns := fun mem => (lt_irrefl _) (lowerHeight mem)
  have turns := enclosing_turns_of_lower_gaps order absent (fun {_} => lowerHeight)
  have turnPort {j : Fin word.length} (incident : IncidentCut chain.lowerColumns g j) :
      portColumn g j = j.castSucc ∧ j.succ = g ∧ portColumn g j ∈ chain.lowerColumns := by
    have last (j : Fin word.length) : j.castSucc ≠ g :=
      fun same => j.isLt.ne (congrArg Fin.val same)
    rcases incident with ⟨eq,_⟩ | ⟨eq,mem⟩
    · exact (last j eq).elim
    · exact ⟨ite_eq_right (last j),eq,by simpa only [portColumn,ite_eq_right (last j)] using mem⟩
  let ports : Set (Nat × Wall word.length) := {w | ∃ j : Fin word.length,
    blocks.index j.castSucc ≠ blocks.index j.succ ∧ GapIncident w.2.2 j ∧
      w.2.2 ∈ blocks.columns i ∧ j.val % 2 = w.1}
  have active {side p} (req : (side,p) ∈ ports) : p.2 ∈ insert g chain.lowerColumns := by
    obtain ⟨_,_,_,pm,_⟩ := req
    exact columns ▸ pm
  have notKept {j : Fin word.length} (cross : blocks.index j.castSucc ≠ blocks.index j.succ) :
      ¬ RetainedCut (partition.part 0) j := by
    rw [lowerPart]
    intro kept
    have member {p} (pm : p ∈ chain.lowerColumns) : p ∈ blocks.columns i :=
      columns.symm ▸ Finset.mem_insert_of_mem pm
    exact cross ((blocks.mem_columns.mp (member kept.1)).symm.trans (blocks.mem_columns.mp (member kept.2)))
  have ready : OutermostExposure lower g ports := by
    constructor
    · intro j incident a
      obtain ⟨atP,eq,mem⟩ := turnPort incident
      apply (free _ _).mpr
      have leaves : ¬ RetainedCut (partition.part 0) j := by
        intro kept
        have old : j.succ ∈ chain.lowerColumns := lowerPart ▸ kept.2
        exact absent (eq ▸ old)
      exact childOrder.exposed j leaves (lowerPart.symm ▸ mem) (Or.inl atP) a
    · intro side p req mem
      obtain ⟨j,cross,incident,_,rfl⟩ := req
      refine ⟨(free _ _).mpr (childOrder.exposed j (notKept cross) (lowerPart.symm ▸ mem) incident p.1),?_⟩
      intro k atCut _
      obtain ⟨atP,atG,turnMem⟩ := turnPort atCut
      have terminal : (portColumn g k).val = (RayDiagram.word pre).length := by
        rw [atP]
        have eq : k.val + 1 = word.length := congrArg Fin.val atG
        exact Nat.succ.inj (eq.trans length)
      have turnPart : portColumn g k ∈ partition.part 0 := lowerPart.symm ▸ turnMem
      have pPart : p.2 ∈ partition.part 0 := lowerPart.symm ▸ mem
      rw [coord]
      by_cases same : p.2 = portColumn g k
      · rcases p with ⟨a,q⟩
        change q = _ at same
        subst q
        have walls := childOrder.order.ordered _ turnPart
        cases a
        · exact ⟨le_rfl,walls.le⟩
        · exact ⟨walls.le,le_rfl⟩
      · have inside := enclosure _ turnPart (attachesInPart _ turnPart terminal) _ pPart same
        have walls := childOrder.order.ordered _ pPart
        rcases p with ⟨a,q⟩
        cases a
        · exact ⟨inside.1.le,(walls.trans inside.2).le⟩
        · exact ⟨(inside.1.trans walls).le,inside.2.le⟩
  obtain ⟨out,keep,encloses,exposed⟩ :=
    (outermost_extension_with_exposure_iff lower absent turns ports (fun {_ _} req => active req)).mpr ready
  let walls : PartialWallOrder first word.get (blocks.columns i) := columns.symm ▸ out
  have outCoord : walls.coord = out.coord := carryCoord columns.symm out
  have outFree (side : Nat) (p : Wall word.length) :
      walls.Exposed side p ↔ out.Exposed side p := carryFree columns.symm out side p
  let result : blocks.LocalWallOrder height i := ⟨walls,by
    intro p q pm qm overlaps low
    rw [outCoord]
    rcases Finset.mem_insert.mp (columns ▸ pm) with rfl | pl
    · have ng : q ≠ g := fun eq => by subst q; exact (lt_irrefl _) low
      exact ((highest qm ng).not_ge low.le).elim
    rcases Finset.mem_insert.mp (columns ▸ qm) with rfl | ql
    · exact encloses p pl
    have nest := childOrder.contains (lowerPart.symm ▸ pl) (lowerPart.symm ▸ ql) overlaps low
    rw [← coord] at nest
    exact ⟨(keep ql pl).mpr nest.1,(keep pl ql).mpr nest.2⟩,by
    intro j cross p incident pm a
    exact (outFree _ _).mpr (exposed _ _ ⟨j,cross,incident,pm,rfl⟩)⟩
  apply blocks.hasCheckedComponentOrder_of_outermost top gm (@highest) result
  · intro p pm ne
    change InsideTunnel (coordinateInterval walls.coord p) (coordinateInterval walls.coord g)
    rw [outCoord]
    exact encloses p ((Finset.mem_insert.mp (columns ▸ pm)).resolve_left ne)
  · intro j k crosses meets left right same
    have lo := (blocks.span_edges_at_interfaces checked top gm (@highest) crosses).1 left
    have hi := (blocks.span_edges_at_interfaces checked top gm (@highest) meets).2 right
    have ne := parity (markerPoint j) (markerPoint k) lo.symm hi.symm
    change (j.val + 1) % 2 ≠ (k.val + 1) % 2 at ne
    omega

/-- A covered unmarked final turn with no visible ray whose attachment
is the highest gap below the ceiling. -/
structure CoveredFinalTurnWithOneChild {word : List Junction} {x : WordPoint word → Nat}
    {height : RunIndex word → Nat} (order : WordDrawingOrder x height)
    (injective : Function.Injective height) where
  prefixRuns : List Run
  last : Run
  drawing : drawWord x height = prefixRuns ++ [last]
  nonempty : prefixRuns ≠ []
  unmarked : last.marks = []
  covered : GapCovered x height (Fin.last word.length)
  visible : ∀ j, ¬ VisibleToGap x height j (Fin.last word.length)
  attaches : ∀ p : Gap word, p.val + 1 = word.length → ∀ q : Gap word, q ≠ p →
    (gapSegment order injective q).Within (gapSegment order injective (Fin.last word.length)) →
    (gapSegment order injective q).height < (gapSegment order injective (Fin.last word.length)).height →
    height (gapRun word q) < height (gapRun word p)

theorem CoveredFinalTurnWithOneChild.assemble
    {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
    {first : Bool} {blocks : Blocks first x} {i : Fin (blocks.boundaries + 1)}
    {order : WordDrawingOrder x height} {injective : Function.Injective height}
    (shape : CoveredFinalTurnWithOneChild order injective)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true)
    (top : ∀ a b : Gap word, blocks.index a = blocks.index b ↔
      topComponent checked (gapSegment order injective a) = topComponent checked (gapSegment order injective b))
    (gm : Fin.last word.length ∈ blocks.columns i)
    (highest : ∀ {p}, p ∈ blocks.columns i → p ≠ Fin.last word.length →
      height (gapRun word p) < height (gapRun word (Fin.last word.length)))
    (smaller : ∀ w : List Junction, w.length < word.length → CheckedComponentOrders w)
    (smallerParity : ∀ w : List Junction, w.length < word.length → CheckedSpanSides w) :
    blocks.HasCheckedComponentOrder order injective i := by
  obtain ⟨pre,r,drawn,nonempty,unmarked,covered,visible,attach⟩ := shape
  have read := (word_drawWord_of_order order).symm.trans (congrArg RayDiagram.word drawn)
  subst word
  obtain ⟨n,⟨chain⟩⟩ := exists_covered_ceiling_chain order injective stations checked covered
  have zero : n = 0 := Nat.eq_zero_of_not_pos (fun pos => visible _ (chain.ray ⟨0,pos⟩).property)
  subst n
  have columns := blocks.columns_eq_insert_lowerColumns chain checked top gm (@highest)
  have length : (RayDiagram.word pre).length < (RayDiagram.word (pre ++ [r])).length := by
    have letters := word_snoc_unmarked pre.dropLast (pre.getLast nonempty) r unmarked
    rw [List.dropLast_append_getLast nonempty] at letters
    rw [letters,List.length_append,List.length_singleton]
    exact Nat.lt_succ_self _
  have roof := (blocks.highest_gap_eq_top_root checked top gm (@highest)).symm ▸
    (topComponent checked (gapSegment order injective (Fin.last _))).property
  have span := spanSidesOpposite_of_covered_unmarked_final stations checked drawn nonempty unmarked
    roof covered smallerParity
  apply blocks.hasCheckedComponentOrder_of_covered_final_turn_with_one_child stations checked top
    drawn nonempty unmarked chain columns _ (smaller _ length) span
  intro p before q own ne
  have low := (chain.mem_lowerColumns_iff_within checked).mp (chain.mem_lowerColumns.mpr ⟨0,own⟩)
  exact attach p before q ne low.2 low.1

/-- An unmarked covered final turn with an exposed attaching gap. -/
structure CoveredFinalTurnWithExposedChild {word : List Junction} {x : WordPoint word → Nat}
    {height : RunIndex word → Nat} (order : WordDrawingOrder x height)
    (injective : Function.Injective height) where
  prefixRuns : List Run
  lastRun : Run
  drawing : drawWord x height = prefixRuns ++ [lastRun]
  nonempty : prefixRuns ≠ []
  unmarked : lastRun.marks = []
  covered : GapCovered x height (Fin.last word.length)
  turn : Fin word.length
  atEnd : turn.succ = Fin.last word.length
  isTurn : (word.get turn).switchWalls = false
  lower : LowerComponent (gapSegment order injective (Fin.last word.length))
  inside : lower.val.ofBelowHeight.Within (gapSegment order injective (Fin.last word.length))
  attaches : (gapSegment order injective turn.castSucc).Within lower.val.ofBelowHeight
  exposable : AttachingGapCanBeExposed order injective turn.castSucc
    lower.val.ofBelowHeight (turn.val % 2)

/-- A nonroot attaching gap uses the child's overlap comparisons to
enclose any same-side exterior port of that child. -/
def CoveredFinalTurnWithExposedChild.PortsCompatible
    {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
    {order : WordDrawingOrder x height} {injective : Function.Injective height}
    {first : Bool} (shape : CoveredFinalTurnWithExposedChild order injective) (blocks : Blocks first x) : Prop :=
  gapSegment order injective shape.turn.castSucc = shape.lower.val.ofBelowHeight ∨
    ∀ (k : Fin word.length) (p : Gap word),
      blocks.index k.castSucc ≠ blocks.index k.succ → GapIncident p k →
      (gapSegment order injective p).Within shape.lower.val.ofBelowHeight →
      k.val % 2 = shape.turn.val % 2 → p ≠ shape.turn.castSucc →
      GapOverlap x p shape.turn.castSucc ∧ height (gapRun word p) < height (gapRun word shape.turn.castSucc)

theorem CoveredFinalTurnWithExposedChild.assemble
    {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
    {first : Bool} {blocks : Blocks first x} {i : Fin (blocks.boundaries + 1)}
    {order : WordDrawingOrder x height} {injective : Function.Injective height}
    (shape : CoveredFinalTurnWithExposedChild order injective)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true)
    (top : ∀ a b : Gap word, blocks.index a = blocks.index b ↔
      topComponent checked (gapSegment order injective a) = topComponent checked (gapSegment order injective b))
    (gm : Fin.last word.length ∈ blocks.columns i)
    (highest : ∀ {p}, p ∈ blocks.columns i → p ≠ Fin.last word.length →
      height (gapRun word p) < height (gapRun word (Fin.last word.length)))
    (fits : shape.PortsCompatible blocks)
    (smaller : ∀ w : List Junction, w.length < word.length → CheckedComponentOrders w) :
    blocks.HasCheckedComponentOrder order injective i := by
  obtain ⟨pre,r,drawn,nonempty,unmarked,covered,j,last,turn,lower,inside,attaches,exposable⟩ := shape
  have read := (word_drawWord_of_order order).symm.trans (congrArg RayDiagram.word drawn)
  subst word
  let word := RayDiagram.word (pre ++ [r])
  let g := Fin.last word.length
  let p := j.castSucc
  let seg := gapSegment order injective
  have length : (RayDiagram.word pre).length < word.length := by
    have letters := word_snoc_unmarked pre.dropLast (pre.getLast nonempty) r unmarked
    rw [List.dropLast_append_getLast nonempty] at letters
    change _ < (RayDiagram.word (pre ++ [r])).length
    rw [letters,List.length_append,List.length_singleton]
    exact Nat.lt_succ_self _
  obtain ⟨m,⟨chain⟩⟩ := exists_covered_ceiling_chain order injective stations checked covered
  have columns := blocks.columns_eq_insert_lowerColumns chain checked top gm (@highest)
  exact blocks.hasCheckedComponentOrder_of_covered_final_turn_with_exposed_port stations checked top
    drawn nonempty unmarked chain columns covered last turn lower inside attaches exposable fits (smaller _ length)

/-- A covered final turn at its attaching child root. -/
structure CoveredFinalTurnAtChildRoot {word : List Junction} {x : WordPoint word → Nat}
    {height : RunIndex word → Nat} (order : WordDrawingOrder x height)
    (injective : Function.Injective height) where
  prefixRuns : List Run
  lastRun : Run
  drawing : drawWord x height = prefixRuns ++ [lastRun]
  nonempty : prefixRuns ≠ []
  unmarked : lastRun.marks = []
  covered : GapCovered x height (Fin.last word.length)
  turn : Fin word.length
  atEnd : turn.succ = Fin.last word.length
  isTurn : (word.get turn).switchWalls = false
  lower : LowerComponent (gapSegment order injective (Fin.last word.length))
  inside : lower.val.ofBelowHeight.Within (gapSegment order injective (Fin.last word.length))
  attaches : gapSegment order injective turn.castSucc = lower.val.ofBelowHeight

theorem CoveredFinalTurnAtChildRoot.assemble
    {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
    {first : Bool} {blocks : Blocks first x} {i : Fin (blocks.boundaries + 1)}
    {order : WordDrawingOrder x height} {injective : Function.Injective height}
    (shape : CoveredFinalTurnAtChildRoot order injective)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true)
    (top : ∀ a b : Gap word, blocks.index a = blocks.index b ↔
      topComponent checked (gapSegment order injective a) = topComponent checked (gapSegment order injective b))
    (gm : Fin.last word.length ∈ blocks.columns i)
    (highest : ∀ {p}, p ∈ blocks.columns i → p ≠ Fin.last word.length →
      height (gapRun word p) < height (gapRun word (Fin.last word.length)))
    (smaller : ∀ w : List Junction, w.length < word.length → CheckedComponentOrders w)
    (_smallerParity : ∀ w : List Junction, w.length < word.length → CheckedSpanSides w) :
    blocks.HasCheckedComponentOrder order injective i := by
  let exposed : CoveredFinalTurnWithExposedChild order injective :=
    ⟨shape.prefixRuns,shape.lastRun,shape.drawing,shape.nonempty,shape.unmarked,shape.covered,
      shape.turn,shape.atEnd,shape.isTurn,shape.lower,shape.inside,
      shape.attaches.symm ▸ Within.refl _,Or.inl shape.attaches⟩
  exact exposed.assemble stations checked top gm highest (Or.inl shape.attaches) smaller

private theorem lower_component_eq_of_common_port
    {runs : List Run} (checked : check runs = true) {roof p : Segment runs}
    {A B : LowerComponent roof}
    (left : p.Within A.val.ofBelowHeight) (right : p.Within B.val.ofBelowHeight) : A = B := by
  by_contra ne
  have separated := below_top_spans_separated checked ne
  have al := span_bounds left
  have br := span_bounds right
  rw [(spans_ofBelowHeight _).1, (spans_ofBelowHeight _).2] at al br
  have width := p.nonempty checked
  omega

/-- The attaching child fixes the end ports of an uncovered final
ceiling, including exterior rays meeting that child's outer edge. -/
private theorem UncoveredFinalTurnWithChild.end_ports
    {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat} {first : Bool}
    {blocks : Blocks first x} {i : Fin (blocks.boundaries + 1)}
    {order : WordDrawingOrder x height} {injective : Function.Injective height}
    (shape : UncoveredFinalTurnWithChild order injective) {m : Nat}
    (chain : CeilingSideChain order injective shape.cut (goingRight word word.length) m)
    (_stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true)
    (top : ∀ a b : Gap word, blocks.index a = blocks.index b ↔
      topComponent checked (gapSegment order injective a) = topComponent checked (gapSegment order injective b))
    (gm : Fin.last word.length ∈ blocks.columns i)
    (highest : ∀ {p}, p ∈ blocks.columns i → p ≠ Fin.last word.length →
      height (gapRun word p) < height (gapRun word (Fin.last word.length)))
    (columns : chain.columns = shape.cut.sideColumns blocks i (goingRight word word.length))
    (attach : shape.turn.castSucc ∈ chain.columns)
    (parity : ∀ t, (chain.component t).lower.val.ofBelowHeight.SpanSidesOpposite) :
    ∃ phase : Nat, (∀ k : Fin m, (chain.ray k).val.val % 2 = (phase + k.val) % 2) ∧
      shape.cut.EndPorts chain blocks i phase := by
  let g := Fin.last word.length
  let j := shape.turn
  let p := j.castSucc
  let b := goingRight word word.length
  let e := if b then (0 : Fin (m + 1)) else Fin.last m
  obtain ⟨t, own⟩ := chain.mem_columns.mp attach
  have prior : goingRight word p.val = !b := by
    have flip := travel_reverses_at_turn shape.noRay
    change goingRight word j.succ.val = !goingRight word p.val at flip
    rw [shape.last] at flip
    change b = !goingRight word p.val at flip
    cases h : goingRight word p.val <;> simp_all
  have atTurn : g.castSucc = markerPoint j := Fin.ext (congrArg Fin.val shape.last).symm
  have endChild : t = e := by
    cases dir : b
    · have right : x (gapRight word g) = x (gapRight word p) := by
        congr 1
        change (if b then g.succ else g.castSucc) =
          (if goingRight word p.val then p.succ else p.castSucc)
        simp only [prior,dir,Bool.not_false,Bool.false_eq_true,ite_false,ite_true,atTurn]
        rfl
      simpa only [e,dir,Bool.false_eq_true,ite_false] using
        (chain.owner_at_ceiling_end checked own).2 right.le
    · have left : x (gapLeft word p) = x (gapLeft word g) := by
        congr 1
        change (if goingRight word p.val then p.castSucc else p.succ) =
          (if b then g.castSucc else g.succ)
        simp only [prior,dir,Bool.not_true,Bool.false_eq_true,ite_false,ite_true,atTurn]
        rfl
      simpa only [e,dir,ite_true] using (chain.owner_at_ceiling_end checked own).1 left.le
  have atEnd : chain.Owns e p := endChild ▸ own
  have lower p' (inc : GapIncident g p') : p' = j := by
    rcases inc with first | last
    · exact (p'.isLt.ne (congrArg Fin.val first.symm)).elim
    · exact Fin.ext (Nat.succ.inj (congrArg Fin.val (last.symm.trans shape.last.symm)))
  have wordEnd := shape.cut.span_edge_at_final_endpoint order injective
  change (if b then (gapSegment order injective g).spanRight = x g.succ
    else (gapSegment order injective g).spanLeft = x g.succ) at wordEnd
  have index : j.val + 1 = word.length := congrArg Fin.val shape.last
  have span := spanSidesOpposite_of_check order injective checked g
  have atExterior (k : Fin word.length) {q : Gap word} (qm : q ∈ shape.cut.sideColumns blocks i b)
      (inc : GapIncident q k) (cross : blocks.index k.castSucc ≠ blocks.index k.succ) :
      chain.Owns e q ∧ k.val % 2 = j.val % 2 := by
    obtain ⟨inBlock,_,side⟩ := shape.cut.mem_sideColumns.mp qm
    obtain ⟨t,own⟩ := chain.mem_columns.mp (columns.symm ▸ qm)
    have ray := (blocks.atBoundary k cross).1
    have asPort : q = rightTunnelColumn word k ∨ q = leftTunnelColumn word k := by
      cases dir : goingRight word k.val <;>
        simpa [GapIncident, leftTunnelColumn, rightTunnelColumn, dir, or_comm] using inc
    have idx := (blocks.mem_columns.mp inBlock).symm
    rcases asPort with rfl | rfl
    · have edge := (blocks.span_edges_at_interfaces checked top gm highest cross).1 idx
      have atPoint := congrArg x (adjacent_ray_gaps k ray).2
      have le : x (gapLeft word (rightTunnelColumn word k)) ≤ x (gapLeft word g) :=
        (atPoint.trans edge.symm).le.trans (span_bounds (Within.refl (gapSegment order injective g))).1
      have first := (chain.owner_at_ceiling_end checked own).1 le
      have atOwn : chain.Owns 0 (rightTunnelColumn word k) := first ▸ own
      by_cases dir : b = true
      · have right : (gapSegment order injective g).spanRight = x g.succ := by
          rwa [ite_eq_left dir] at wordEnd
        have diff := span (markerPoint k) g.succ edge.symm right.symm
        change (k.val + 1) % 2 ≠ (word.length + 1) % 2 at diff
        refine ⟨by simpa [e,dir] using atOwn,?_⟩
        omega
      · have far : shape.cut.left < x (gapLeft word (rightTunnelColumn word k)) := by
          change (if b then x (gapRight word (rightTunnelColumn word k)) ≤ shape.cut.left
            else shape.cut.left < x (gapLeft word (rightTunnelColumn word k))) at side
          rwa [ite_eq_right dir] at side
        exact ((le.trans shape.cut.inside.1).not_gt far).elim
    · have edge := (blocks.span_edges_at_interfaces checked top gm highest cross).2 idx
      have atPoint := congrArg x (adjacent_ray_gaps k ray).1
      have le : x (gapRight word g) ≤ x (gapRight word (leftTunnelColumn word k)) :=
        (span_bounds (Within.refl (gapSegment order injective g))).2.trans (edge.trans atPoint.symm).le
      have finish := (chain.owner_at_ceiling_end checked own).2 le
      have atOwn : chain.Owns (Fin.last m) (leftTunnelColumn word k) := finish ▸ own
      by_cases dir : b = true
      · have near : x (gapRight word (leftTunnelColumn word k)) ≤ shape.cut.left := by
          change (if b then x (gapRight word (leftTunnelColumn word k)) ≤ shape.cut.left
            else shape.cut.left < x (gapLeft word (leftTunnelColumn word k))) at side
          rwa [ite_eq_left dir] at side
        exact (shape.cut.inside.2.not_ge (le.trans near)).elim
      · have left : (gapSegment order injective g).spanLeft = x g.succ := by
          rwa [ite_eq_right dir] at wordEnd
        have diff := span g.succ (markerPoint k) left.symm edge.symm
        change (word.length + 1) % 2 ≠ (k.val + 1) % 2 at diff
        refine ⟨by simpa [e,dir] using atOwn,?_⟩
        omega

  have goalPorts (phase : Nat)
      (endPhase : j.val % 2 = (if b then (phase + 1) % 2 else (phase + m) % 2)) :
      shape.cut.EndPorts chain blocks i phase := by
    intro k q qm inc port
    have ⟨own, page⟩ : chain.Owns e q ∧ k.val % 2 = j.val % 2 := by
      rcases port with roof | cross
      · have kj := lower k roof
        subst k
        have qj := inc.resolve_right (fun same => (shape.cut.mem_sideColumns.mp qm).2.1
          (same.trans shape.last))
        exact ⟨qj.symm ▸ atEnd,rfl⟩
      · exact atExterior k qm inc cross
    change if b then chain.Owns 0 q ∧ k.val % 2 = (phase + 1) % 2
      else chain.Owns (Fin.last m) q ∧ k.val % 2 = (phase + m) % 2
    rw [page]
    cases dir : b <;> simp only [e,dir,Bool.false_eq_true,ite_false,ite_true] at own endPhase ⊢
    · exact ⟨own,endPhase⟩
    · exact ⟨own,endPhase⟩
  by_cases empty : m = 0
  · let phase := if b then j.val + 1 else j.val
    refine ⟨phase,(fun k => False.elim (by have := k.isLt; omega)),goalPorts _ ?_⟩
    cases dir : b
    · simp [phase, dir, empty]
    · simp [phase, dir]
      omega
  have pos := Nat.pos_of_ne_zero empty
  let firstRay : Fin m := ⟨0,pos⟩
  let lastRay : Fin m := ⟨m-1,by omega⟩
  let phase := (chain.ray firstRay).val.val % 2
  have alternate : ∀ k : Fin m, (chain.ray k).val.val % 2 = (phase + k.val) % 2 :=
    chain.alternating_contact_phase parity pos
  have eqChild : (chain.component e).lower = shape.child :=
    lower_component_eq_of_common_port checked atEnd shape.attaches
  have rightPhase (s : WordPoint word) (edge : x s = (chain.component e).lower.val.ofBelowHeight.spanRight) :
      (s.val + 1) % 2 = rightEndParity word g := by
    rw [eqChild] at edge
    have spanBound := span_bounds shape.attaches
    have fromLeft : shape.child.val.spanLeft ≤ x (gapLeft word p) :=
      (spans_ofBelowHeight shape.child.val).1.symm.trans_le spanBound.1
    have toRight : x (gapRight word p) ≤ shape.child.val.spanRight :=
      spanBound.2.trans_eq (spans_ofBelowHeight shape.child.val).2
    have onSide := (chain.component e).property
    change (if b then (chain.component e).lower.val.spanRight ≤ shape.cut.left
      else shape.cut.left < (chain.component e).lower.val.spanLeft) at onSide
    rw [eqChild] at onSide
    obtain ⟨childGap,atChildGap⟩ := (gapSegment_bijective order injective).2 shape.child.val.ofBelowHeight
    have childParity : shape.child.val.ofBelowHeight.SpanSidesOpposite :=
      atChildGap ▸ spanSidesOpposite_of_check order injective checked childGap
    cases dir : b
    · have right : x (gapRight word g) = x (gapRight word p) := by
        congr 1
        change (if b then g.succ else g.castSucc) =
          (if goingRight word p.val then p.succ else p.castSucc)
        simp only [prior,dir,Bool.not_false,Bool.false_eq_true,ite_false,ite_true,atTurn]
        rfl
      have starts : shape.cut.left < shape.child.val.spanLeft := by simpa [dir] using onSide
      exact child_side_phase_at_boundary checked shape.child true
        ⟨shape.cut.inside.1.trans starts.le, fromLeft.trans_lt ((order.gaps p).trans_eq right.symm),
          right.trans_le toRight⟩ childParity s (edge.trans (spans_ofBelowHeight _).2)
    · have left : x (gapLeft word p) = x (gapLeft word g) := by
        congr 1
        change (if goingRight word p.val then p.castSucc else p.succ) =
          (if b then g.castSucc else g.succ)
        simp only [prior,dir,Bool.not_true,Bool.false_eq_true,ite_false,ite_true,atTurn]
        rfl
      have ends : shape.child.val.spanRight ≤ shape.cut.left := by simpa [dir] using onSide
      exact child_side_phase_at_boundary checked shape.child false
        ⟨fromLeft.trans_eq left, left.symm.trans_lt ((order.gaps p).trans_le toRight),
          ends.trans shape.cut.inside.2.le⟩ childParity s (edge.trans (spans_ofBelowHeight _).2)
  refine ⟨phase,alternate,goalPorts _ ?_⟩
  cases dir : b
  · have atLast : lastRay.succ = Fin.last m := Fin.ext (by change m-1+1=m; omega)
    obtain ⟨s, right⟩ := span_right_word_point order injective (chain.component e).lower.val.ofBelowHeight
    have page := rightPhase s right
    have left := chain.rightStart lastRay
    rw [atLast] at left
    have edge : x (markerPoint (chain.ray lastRay).val) = (chain.component e).lower.val.ofBelowHeight.spanLeft := by
      simpa only [e,dir,Bool.false_eq_true,ite_false,spans_ofBelowHeight] using left.symm
    have different := parity e (markerPoint (chain.ray lastRay).val) s edge right
    have fold := alternate lastRay
    change (chain.ray lastRay).val.val % 2 = (phase + (m-1)) % 2 at fold
    change ((chain.ray lastRay).val.val+1) % 2 ≠ s.val % 2 at different
    change (s.val+1) % 2 = (if b then word.length % 2 else (word.length+1) % 2) at page
    simp only [dir,Bool.false_eq_true,ite_false] at page ⊢
    omega
  · have right := chain.leftEnd firstRay
    rw [show firstRay.castSucc = 0 from rfl] at right
    have edge : x (markerPoint (chain.ray firstRay).val) = (chain.component e).lower.val.ofBelowHeight.spanRight := by
      simpa only [e,dir,ite_true,spans_ofBelowHeight] using right.symm
    have page := rightPhase (markerPoint (chain.ray firstRay).val) edge
    change ((chain.ray firstRay).val.val + 2) % 2 =
      (if b then word.length % 2 else (word.length+1) % 2) at page
    simp only [dir,ite_true] at page ⊢
    dsimp [phase]
    omega

/-- An uncovered final turn with an attaching port that can be
exposed in the inherited child order. -/
structure FinalTurnWithExposedChildPhase {word : List Junction} {x : WordPoint word → Nat}
    {height : RunIndex word → Nat} (order : WordDrawingOrder x height)
    (injective : Function.Injective height)
    extends UncoveredFinalTurnWithChild order injective where
  prefixRuns : List Run
  finalRun : Run
  drawing : drawWord x height = prefixRuns ++ [finalRun]
  nonempty : prefixRuns ≠ []
  unmarked : finalRun.marks = []
  exposed : AttachingGapCanBeExposed order injective turn.castSucc
    child.val.ofBelowHeight (turn.val % 2)

/-- At a final turn, the attaching child's root already encloses
its exterior ports. Otherwise the geometric comparisons suffice. -/
def FinalTurnWithExposedChildPhase.PortsCompatible
    {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
    {order : WordDrawingOrder x height} {injective : Function.Injective height}
    {first : Bool} (shape : FinalTurnWithExposedChildPhase order injective)
    (blocks : Blocks first x) (i : Fin (blocks.boundaries + 1)) : Prop :=
  shape.cut.PortsCompatible blocks i height ∨
    gapSegment order injective shape.turn.castSucc = shape.child.val.ofBelowHeight

set_option maxHeartbeats 1400000 in
/-- An exposed attaching gap reassembles the final turn when its
exterior ports meet the required comparisons. -/
theorem FinalTurnWithExposedChildPhase.assemble
    {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
    {order : WordDrawingOrder x height} {injective : Function.Injective height}
    {first : Bool} {blocks : Blocks first x} {i : Fin (blocks.boundaries + 1)}
    (shape : FinalTurnWithExposedChildPhase order injective)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true)
    (top : ∀ a b : Gap word, blocks.index a = blocks.index b ↔
      topComponent checked (gapSegment order injective a) = topComponent checked (gapSegment order injective b))
    (gm : Fin.last word.length ∈ blocks.columns i)
    (highest : ∀ {p}, p ∈ blocks.columns i → p ≠ Fin.last word.length →
      height (gapRun word p) < height (gapRun word (Fin.last word.length)))
    (compatible : shape.PortsCompatible blocks i)
    (smaller : ∀ w : List Junction, w.length < word.length → CheckedComponentOrders w) :
    blocks.HasCheckedComponentOrder order injective i := by
  obtain ⟨frame,pre,r,drawn,nonempty,unmarked,exposed⟩ := shape
  classical
  have read := (word_drawWord_of_order order).symm.trans (congrArg RayDiagram.word drawn)
  subst word
  let word := RayDiagram.word (pre ++ [r])
  let g := Fin.last word.length
  let seg := gapSegment order injective
  let j := frame.turn
  have lengthRead := word_snoc_unmarked pre.dropLast (pre.getLast nonempty) r unmarked
  rw [List.dropLast_append_getLast nonempty] at lengthRead
  have length : word.length = (RayDiagram.word pre).length + 1 := by
    change (RayDiagram.word (pre ++ [r])).length = _
    rw [lengthRead,List.length_append,List.length_singleton]
  have shorter : (RayDiagram.word pre).length < word.length := length ▸ Nat.lt_succ_self _
  have index : j.val = (RayDiagram.word pre).length :=
    Nat.succ.inj ((congrArg Fin.val frame.last).trans length)
  have whole : check (pre ++ [r]) = true := drawn ▸ checked
  have run := (Segment.ofColumn_first_of_final_run nonempty whole g length).1
  have maximal := final_gap_isTop blocks checked top drawn rfl gm (fun _ => highest)
  have within : (seg j.castSucc).Within (seg g) := frame.attaches.trans frame.inside
  have same := (topComponent_eq_iff_common_container checked).mpr ⟨seg g,within,Within.refl _⟩
  have mem : j.castSucc ∈ blocks.columns i := blocks.mem_columns.mpr
    ((blocks.mem_columns.mp gm).trans ((top j.castSucc g).mpr same).symm)
  have ne : j.castSucc ≠ g := fun eq => j.isLt.ne (congrArg Fin.val eq)
  have side := frame.cut.mem_terminal_prefix_side order mem ne
  have nonemptySide := frame.cut.side_nonempty_of_mem_sideColumns checked top gm (fun _ => highest) side
  obtain ⟨m,⟨chain⟩⟩ := blocks.exists_ceiling_side_chain frame.cut order injective stations checked gm
    (fun _ => highest) (goingRight word word.length) nonemptySide
  have columns := chain.columns_eq_sideColumns frame.cut checked top gm (fun _ => highest)
  have parity (t : Fin (m + 1)) : (chain.component t).lower.val.ofBelowHeight.SpanSidesOpposite := by
    obtain ⟨q,atQ⟩ := (gapSegment_bijective order injective).2 (chain.component t).lower.val.ofBelowHeight
    exact atQ ▸ spanSidesOpposite_of_check order injective checked q
  obtain ⟨phase,alternate,ends⟩ :=
    frame.end_ports chain stations checked top gm (@highest) columns (columns.symm ▸ side) parity
  have attach (t : Fin (m + 1)) (p : Gap word) (own : chain.Owns t p)
      (last : p.val = (RayDiagram.word pre).length) :
      (∀ q, chain.Owns t q → q ≠ p → height (gapRun word q) < height (gapRun word p)) ∨
      (∀ k : Fin word.length, chain.Owns t k.castSucc → chain.Owns t k.succ →
        k.val % 2 ≠ (RayDiagram.word pre).length % 2) := by
    have same : p = j.castSucc := Fin.ext (last.trans index.symm)
    subst p
    have childEq := lower_component_eq_of_common_port checked own frame.attaches
    rcases exposed with root | cutFree
    · apply Or.inl
      intro q qm different
      have under : (seg q).Within (seg j.castSucc) := by
        change (seg q).Within (chain.component t).lower.val.ofBelowHeight at qm
        rw [childEq] at qm
        exact (show seg j.castSucc = _ from root).symm ▸ qm
      have low := lt_of_le_of_ne under.height_le
        (fun eq => different (gapSegment_injective order injective (under.eq_of_height_eq checked eq)))
      simpa only [seg, Segment.height, gapSegment_height] using low
    · apply Or.inr
      intro k left right
      change (seg k.castSucc).Within (chain.component t).lower.val.ofBelowHeight at left
      change (seg k.succ).Within (chain.component t).lower.val.ofBelowHeight at right
      rw [childEq] at left right
      exact index ▸ cutFree k left right
  have opposite {j k : Fin word.length}
      (crossJ : blocks.index j.castSucc ≠ blocks.index j.succ)
      (crossK : blocks.index k.castSucc ≠ blocks.index k.succ)
      (enter : blocks.index (rightTunnelColumn word j) = i)
      (exit : blocks.index (leftTunnelColumn word k) = i) :
      j.val % 2 ≠ k.val % 2 := by
    intro equal
    have left := (blocks.span_edges_at_interfaces checked top gm (@highest) crossJ).1 enter
    have right := (blocks.span_edges_at_interfaces checked top gm (@highest) crossK).2 exit
    have different := spanSidesOpposite_of_check order injective checked g (markerPoint j) (markerPoint k) left.symm right.symm
    change (j.val + 1) % 2 ≠ (k.val + 1) % 2 at different
    omega
  have shorterOrders := smaller _ shorter
  have compat : frame.cut.PortsCompatible blocks i height ∨ seg j.castSucc = frame.child.val.ofBelowHeight := compatible
  rcases compat with geometry | atRoot
  · exact blocks.hasCheckedComponentOrder_of_maximal_final_run order injective stations checked top
      frame.cut gm (fun _ => highest) drawn whole nonempty run
      (CeilingCut.maximal_unmarked_final_run unmarked _ run maximal) chain phase alternate ends attach
      geometry (fun {_ _} => opposite) shorterOrders
  have childUnder (t : Fin (m + 1)) : (chain.component t).lower.val.ofBelowHeight.Within (seg g) := by
    obtain ⟨q,atQ⟩ := (gapSegment_bijective order injective).2 (chain.component t).lower.val.ofBelowHeight
    have own : chain.Owns t q := by
      change (seg q).Within (chain.component t).lower.val.ofBelowHeight
      rw [show seg q = _ from atQ]
      exact Within.refl _
    exact atQ ▸ ((chain.mem_columns_iff_within_side checked).mp (chain.mem_columns.mpr ⟨t,own⟩)).2.1
  let b := goingRight word word.length
  let partition := chain.partition first phase stations checked alternate
  have owners (t : Fin (m + 1)) (q : Gap word) : q ∈ partition.part t ↔ chain.Owns t q :=
    chain.mem_partition_part first phase stations checked alternate
  have inherit (t : Fin (m + 1)) :
      ∃ child : partition.ChildOrder height t, ∀ u ∈ partition.part t,
        (∀ q ∈ partition.part t, q ≠ u → height (gapRun word q) < height (gapRun word u)) →
        ∀ q ∈ partition.part t, q ≠ u →
          InsideTunnel (coordinateInterval child.order.coord q) (coordinateInterval child.order.coord u) := by
    obtain ⟨p,underRoof,low,component⟩ := partition.lower_component_columns t drawn whole
      (chain.component t).lower (childUnder t) (owners t)
    exact partition.exists_child_order_of_maximal_final_run_with_enclosure order injective drawn whole nonempty
      (Segment.ofColumn whole g) run (CeilingCut.maximal_unmarked_final_run unmarked _ run maximal)
      p underRoof low component (by
        intro p pm last
        rcases attach t p ((owners t p).mp pm) last with high | free
        · exact Or.inl (fun q qm ne => high q ((owners t q).mp qm) ne)
        · exact Or.inr (fun j kept => free j ((owners _ _).mp kept.1) ((owners _ _).mp kept.2))) shorterOrders
  let children (t : Fin (m + 1)) := (inherit t).choose
  obtain ⟨localSide,compare⟩ := frame.cut.exists_side_wall_order_of_chain_with_comparisons checked stations
    top gm (fun _ => highest) phase chain alternate children ends
  have otherEmpty (a : Bool) (different : a ≠ b) : frame.cut.sideColumns blocks i a = ∅ := by
    apply Finset.not_nonempty_iff_eq_empty.mp
    rintro ⟨p,pm⟩
    have location := frame.cut.side_columns_before_after order pm
    change (if (a == b) = true then p.val < g.val else g.val < p.val) at location
    have absent : (a == b) ≠ true := fun eq => different (beq_iff_eq.mp eq)
    have after : g.val < p.val := by simpa only [absent,Bool.false_eq_true,↓reduceIte] using location
    exact (Nat.not_lt_of_ge (Nat.le_of_lt_succ p.isLt)) after
  let sides (a : Bool) : CeilingCut.SideWallOrder blocks g height (frame.cut.sideColumns blocks i a) :=
    if eq : a = b then eq.symm ▸ localSide else CeilingCut.SideWallOrder.of_empty (otherEmpty a eq)
  have sideEq : sides b = localSide := by simp [sides]
  obtain ⟨result,_,enclosed,_⟩ :=
    frame.cut.exists_local_wall_order_of_compatible_side_orders order gm (fun _ => highest)
      true (fun a => (sides a).order) (fun a => (sides a).nested) (fun a => (sides a).free) (by
      intro u k p inc cross pPort pm diff _
      have atG : GapIncident g u := inc.elim (fun h => Or.inl h.1.symm) (fun h => Or.inr h.1.symm)
      have same : u = j := by
        rcases atG with left | right
        · exact (u.isLt.ne (congrArg Fin.val left.symm)).elim
        · exact Fin.ext (Nat.succ.inj (congrArg Fin.val (right.symm.trans frame.last.symm)))
      subst u
      have portEq : portColumn g j = j.castSucc := by
        have distinct : j.castSucc ≠ g := fun eq => j.isLt.ne (congrArg Fin.val eq)
        simp [portColumn,distinct]
      by_cases samePort : p = j.castSucc
      · exact Or.inl (samePort.trans portEq.symm)
      have pmSide : p ∈ frame.cut.sideColumns blocks i b :=
        frame.cut.mem_terminal_prefix_side order pm diff
      have pMember := ends k pmSide pPort (Or.inr cross)
      have jMember := ends j side (Or.inl rfl) (Or.inl (Or.inr frame.last.symm))
      let endChild := if b then (0 : Fin (m + 1)) else Fin.last m
      have pOwn : chain.Owns endChild p := by
        change if b then chain.Owns 0 p ∧ _ else chain.Owns (Fin.last m) p ∧ _ at pMember
        cases dir : b <;> simp only [endChild,dir,Bool.false_eq_true,↓reduceIte] at pMember ⊢ <;> exact pMember.1
      have jOwn : chain.Owns endChild j.castSucc := by
        change if b then chain.Owns 0 j.castSucc ∧ _ else chain.Owns (Fin.last m) j.castSucc ∧ _ at jMember
        cases dir : b <;> simp only [endChild,dir,Bool.false_eq_true,↓reduceIte] at jMember ⊢ <;> exact jMember.1
      have rootEq := lower_component_eq_of_common_port checked jOwn frame.attaches
      have jHighest (u : Gap word) (own : u ∈ partition.part endChild) (ne : u ≠ j.castSucc) :
          height (gapRun word u) < height (gapRun word j.castSucc) := by
        have under := (owners endChild u).mp own
        change (seg u).Within (chain.component endChild).lower.val.ofBelowHeight at under
        rw [rootEq,← atRoot] at under
        have lt := lt_of_le_of_ne under.height_le
          (fun eq => ne (gapSegment_injective order injective (under.eq_of_height_eq checked eq)))
        simpa only [seg,Segment.height,gapSegment_height] using lt
      have pIn := (owners endChild p).mpr pOwn
      have jIn := (owners endChild j.castSucc).mpr jOwn
      have inside := (inherit endChild).choose_spec _ jIn jHighest _ pIn samePort
      have portMem : portColumn g j ∈ frame.cut.sideColumns blocks i b := by
        rw [portEq]
        exact side
      refine Or.inr ⟨b,pmSide,portMem,?_⟩
      change InsideTunnel (coordinateInterval (sides b).order.coord p)
        (coordinateInterval (sides b).order.coord (portColumn g j))
      rw [portEq,sideEq]
      exact ⟨((compare endChild) jIn pIn).mpr inside.1,((compare endChild) pIn jIn).mpr inside.2⟩)
  exact blocks.hasCheckedComponentOrder_of_outermost top gm (fun {_} => highest) result enclosed (fun {_ _} => opposite)

/-- With no exterior interfaces, attachment exposure and the child
phase suffice to reassemble the final turn. -/
theorem FinalTurnWithExposedChildPhase.assemble_of_no_exterior
    {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
    {order : WordDrawingOrder x height} {injective : Function.Injective height}
    {first : Bool} {blocks : Blocks first x} {i : Fin (blocks.boundaries + 1)}
    (shape : FinalTurnWithExposedChildPhase order injective)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true)
    (top : ∀ a b : Gap word, blocks.index a = blocks.index b ↔
      topComponent checked (gapSegment order injective a) = topComponent checked (gapSegment order injective b))
    (gm : Fin.last word.length ∈ blocks.columns i)
    (highest : ∀ {p}, p ∈ blocks.columns i → p ≠ Fin.last word.length →
      height (gapRun word p) < height (gapRun word (Fin.last word.length)))
    (noExterior : ∀ j : Fin word.length, blocks.index j.castSucc = blocks.index j.succ)
    (smaller : ∀ w : List Junction, w.length < word.length → CheckedComponentOrders w) :
    blocks.HasCheckedComponentOrder order injective i :=
  shape.assemble stations checked top gm highest
    (Or.inl (fun {_ _ _} _ cross _ _ _ _ => (cross (noExterior _)).elim)) smaller

set_option maxHeartbeats 1000000 in
/-- An uncovered terminal turn with aligned span endpoints can be
assembled when the prefix supplies an exposed attaching gap.
The remaining port data come from shorter span parities. -/
theorem Blocks.hasCheckedComponentOrder_of_uncovered_unmarked_final_with_endpoint_span
    {pre : List Run} {r : Run} {first : Bool}
    {x : WordPoint (RayDiagram.word (pre ++ [r])) → Nat}
    {height : RunIndex (RayDiagram.word (pre ++ [r])) → Nat}
    (blocks : Blocks first x) {i : Fin (blocks.boundaries + 1)}
    {order : WordDrawingOrder x height} {injective : Function.Injective height}
    (stations : ∀ {s t}, IsStation (RayDiagram.word (pre ++ [r])) s → x s = x t → s = t)
    (checked : check (drawWord x height) = true)
    (top : ∀ a b : Gap (RayDiagram.word (pre ++ [r])), blocks.index a = blocks.index b ↔
      topComponent checked (gapSegment order injective a) = topComponent checked (gapSegment order injective b))
    (drawn : drawWord x height = pre ++ [r]) (nonempty : pre ≠ []) (unmarked : r.marks = [])
    (gm : Fin.last _ ∈ blocks.columns i)
    (highest : ∀ {p}, p ∈ blocks.columns i → p ≠ Fin.last _ →
      height (gapRun _ p) < height (gapRun _ (Fin.last _)))
    (uncovered : ¬ GapCovered x height (Fin.last _))
    (leftEdge : (gapSegment order injective (Fin.last _)).spanLeft = x (gapLeft _ (Fin.last _)))
    (rightEdge : (gapSegment order injective (Fin.last _)).spanRight = x (gapRight _ (Fin.last _)))
    (attached : ∀ (p : Gap (RayDiagram.word (pre ++ [r]))) (lower : LowerComponent (gapSegment order injective (Fin.last _))),
      p.val + 1 = (RayDiagram.word (pre ++ [r])).length →
      (gapSegment order injective p).Within lower.val.ofBelowHeight →
      AttachingGapCanBeExposed order injective p lower.val.ofBelowHeight (p.val % 2))
    (smaller : CheckedComponentOrders (RayDiagram.word pre))
    (smallerParity : CheckedSpanSides (RayDiagram.word pre)) :
    blocks.HasCheckedComponentOrder order injective i := by
  let long := RayDiagram.word (pre ++ [r])
  let short := RayDiagram.word pre
  let g := Fin.last long.length
  let b := goingRight long long.length
  let seg := gapSegment order injective
  have whole : check (pre ++ [r]) = true := drawn ▸ checked
  have wordRead := word_snoc_unmarked pre.dropLast (pre.getLast nonempty) r unmarked
  rw [List.dropLast_append_getLast nonempty] at wordRead
  have length : long.length = short.length + 1 := by
    change (RayDiagram.word (pre ++ [r])).length = (RayDiagram.word pre).length + 1
    rw [wordRead,List.length_append,List.length_singleton]
  have run : (Segment.ofColumn whole g).run = r :=
    (Segment.ofColumn_first_of_final_run nonempty whole g length).1
  have root := blocks.highest_gap_eq_top_root checked top gm (@highest)
  have topGap : (gapSegment order injective (Fin.last long.length)).IsTop := root.symm ▸ (topComponent checked (seg g)).property
  have carry {rs ts : List Run} (eq : rs = ts) (s : Segment rs) :
      s.IsTop → (cast (congrArg Segment eq) s).IsTop := by cases eq; exact id
  have eq : cast (congrArg Segment drawn) (seg g) = Segment.ofColumn whole g := by
    rw [CeilingCut.cast_gapSegment_eq_ofColumn order injective whole drawn g]
    congr 1
  have maximal : (Segment.ofColumn whole g).IsTop := eq ▸ carry drawn _ topGap
  obtain ⟨cut⟩ := blocks.exists_ceiling_cut_of_uncovered order gm uncovered (fun _ => highest)
  by_cases existsLower : ∃ p ∈ blocks.columns i, p ≠ g
  · obtain ⟨p,pm,pg⟩ := existsLower
    have onSide : p ∈ cut.sideColumns blocks i b := cut.mem_terminal_prefix_side order pm pg
    obtain ⟨n,⟨chain⟩⟩ := blocks.exists_ceiling_side_chain cut order injective stations checked gm
      (fun _ => highest) b (cut.side_nonempty_of_mem_sideColumns checked top gm (fun _ => highest) onSide)
    have parity (k : Fin (n + 1)) : (chain.component k).lower.val.ofBelowHeight.SpanSidesOpposite := by
      let lower := (chain.component k).lower
      obtain ⟨q,hq⟩ := (gapSegment_bijective order injective).2 lower.val.ofBelowHeight
      have own : chain.Owns k q := by
        change (gapSegment order injective q).Within lower.val.ofBelowHeight
        rw [hq]
        exact Within.refl _
      have data := (chain.mem_columns_iff_within_side checked).mp (chain.mem_columns.mpr ⟨k,own⟩)
      exact spanParity_of_lower_component_of_top_final_turn lower (hq ▸ data.2.1) stations checked
        drawn whole nonempty unmarked maximal run smallerParity
    obtain ⟨phase,alternates,ends⟩ := blocks.phase_and_end_ports_of_span_parities stations checked top
      gm (fun _ => highest) cut chain leftEdge rightEdge parity
    have left {j : Fin long.length} (cross : blocks.index j.castSucc ≠ blocks.index j.succ)
        (enter : blocks.index (rightTunnelColumn long j) = i) :
        x (gapLeft long g) = x (markerPoint j) :=
      leftEdge.symm.trans ((blocks.span_edges_at_interfaces checked top gm (@highest) cross).1 enter)
    have right {j : Fin long.length} (cross : blocks.index j.castSucc ≠ blocks.index j.succ)
        (exit : blocks.index (leftTunnelColumn long j) = i) :
        x (gapRight long g) = x (markerPoint j) :=
      rightEdge.symm.trans ((blocks.span_edges_at_interfaces checked top gm (@highest) cross).2 exit)
    have span := Segment.spanSidesOpposite_of_endpoint_span stations checked leftEdge rightEdge
    apply blocks.hasCheckedComponentOrder_of_maximal_final_run order injective stations checked top cut gm
      (fun _ => highest) drawn whole nonempty run
      (CeilingCut.maximal_unmarked_final_run unmarked _ run maximal) chain phase alternates ends ?_
      (cut.portsCompatible_of_aligned_interfaces order injective stations checked (fun _ => highest) (@left) (@right))
      ?_ smaller
    · intro k q own last
      have atEnd : q.val + 1 = long.length := by
        change q.val = short.length at last
        exact (congrArg (· + 1) last).trans length.symm
      rcases attached q (chain.component k).lower atEnd own with eqRoot | free
      · apply Or.inl
        intro s sm different
        have inside : (gapSegment order injective s).Within (gapSegment order injective q) := eqRoot.symm ▸ sm
        have low := lt_of_le_of_ne inside.height_le
          (fun eq => different (gapSegment_injective order injective (inside.eq_of_height_eq checked eq)))
        simpa only [seg,Segment.height,gapSegment_height] using low
      · exact Or.inr (fun j a b => last ▸ free j a b)
    · intro j k jc kc enter exit same
      have ne := span (markerPoint j) (markerPoint k)
        (((blocks.span_edges_at_interfaces checked top gm (@highest) jc).1 enter).symm)
        (((blocks.span_edges_at_interfaces checked top gm (@highest) kc).2 exit).symm)
      change (j.val + 1) % 2 ≠ (k.val + 1) % 2 at ne
      exact ne (by omega)
  · apply blocks.hasCheckedComponentOrder_of_no_retained_cuts order injective stations checked top
    intro j both
    by_cases first : j.castSucc = g
    · exact existsLower ⟨j.succ,both.2,fun second => Fin.castSucc_lt_succ.ne (first.trans second.symm)⟩
    · exact existsLower ⟨j.castSucc,both.1,first⟩

/-- An uncovered unmarked final ceiling with aligned span endpoints
and exposed attaching walls. -/
structure UncoveredFinalTurnWithEndpointSpan {word : List Junction} {x : WordPoint word → Nat}
    {height : RunIndex word → Nat} (order : WordDrawingOrder x height)
    (injective : Function.Injective height) where
  prefixRuns : List Run
  last : Run
  drawing : drawWord x height = prefixRuns ++ [last]
  nonempty : prefixRuns ≠ []
  unmarked : last.marks = []
  uncovered : ¬ GapCovered x height (Fin.last word.length)
  leftEdge : (gapSegment order injective (Fin.last word.length)).spanLeft =
    x (gapLeft word (Fin.last word.length))
  rightEdge : (gapSegment order injective (Fin.last word.length)).spanRight =
    x (gapRight word (Fin.last word.length))
  attached : ∀ (p : Gap word) (lower : LowerComponent (gapSegment order injective (Fin.last word.length))),
    p.val + 1 = word.length → (gapSegment order injective p).Within lower.val.ofBelowHeight →
    AttachingGapCanBeExposed order injective p lower.val.ofBelowHeight (p.val % 2)

theorem UncoveredFinalTurnWithEndpointSpan.assemble
    {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat} {first : Bool}
    {blocks : Blocks first x} {i : Fin (blocks.boundaries + 1)}
    {order : WordDrawingOrder x height} {injective : Function.Injective height}
    (shape : UncoveredFinalTurnWithEndpointSpan order injective)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true)
    (top : ∀ a b : Gap word, blocks.index a = blocks.index b ↔
      topComponent checked (gapSegment order injective a) = topComponent checked (gapSegment order injective b))
    (gm : Fin.last word.length ∈ blocks.columns i)
    (highest : ∀ {p}, p ∈ blocks.columns i → p ≠ Fin.last word.length →
      height (gapRun word p) < height (gapRun word (Fin.last word.length)))
    (smaller : ∀ w : List Junction, w.length < word.length → CheckedComponentOrders w)
    (smallerParity : ∀ w : List Junction, w.length < word.length → CheckedSpanSides w) :
    blocks.HasCheckedComponentOrder order injective i := by
  obtain ⟨pre,r,drawn,nonempty,unmarked,uncovered,left,right,attached⟩ := shape
  have read := (word_drawWord_of_order order).symm.trans (congrArg RayDiagram.word drawn)
  subst word
  have wordRead := word_snoc_unmarked pre.dropLast (pre.getLast nonempty) r unmarked
  rw [List.dropLast_append_getLast nonempty] at wordRead
  have shorter : (RayDiagram.word pre).length < (RayDiagram.word (pre ++ [r])).length := by
    rw [wordRead,List.length_append,List.length_singleton]
    exact Nat.lt_succ_self _
  exact blocks.hasCheckedComponentOrder_of_uncovered_unmarked_final_with_endpoint_span
    stations checked top drawn nonempty unmarked gm (@highest) uncovered left right attached
    (smaller _ shorter) (smallerParity _ shorter)

/-- An uncovered initial gap with aligned span endpoints and exposed
attaching walls. -/
structure UncoveredInitialGapWithEndpointSpan {word : List Junction} {x : WordPoint word → Nat}
    {height : RunIndex word → Nat} (order : WordDrawingOrder x height)
    (injective : Function.Injective height) : Prop where
  positive : 0 < word.length
  uncovered : ¬ GapCovered x height (0 : Gap word)
  leftEdge : (gapSegment order injective (0 : Gap word)).spanLeft = x (gapLeft word 0)
  rightEdge : (gapSegment order injective (0 : Gap word)).spanRight = x (gapRight word 0)
  attached : ∀ p q : Gap word, p.val = 1 →
    (gapSegment order injective p).Within (gapSegment order injective q) →
    (gapSegment order injective q).height < (gapSegment order injective (0 : Gap word)).height →
    AttachingGapCanBeExposed order injective p (gapSegment order injective q) 0

/-- The initial ceiling and its attaching gap bound the only lower
component of a covered ceiling. -/
structure CoveredInitialTurnWithOneChild {word : List Junction} {x : WordPoint word → Nat}
    {height : RunIndex word → Nat} (order : WordDrawingOrder x height)
    (injective : Function.Injective height) : Prop where
  positive : 0 < word.length
  covered : GapCovered x height (0 : Gap word)
  attached : ∀ p : Gap word, p.val = 1 →
    (gapSegment order injective p).height < (gapSegment order injective (0 : Gap word)).height ∧
    ∀ q : Gap word, (gapSegment order injective q).Within (gapSegment order injective (0 : Gap word)) →
      (gapSegment order injective q).height < (gapSegment order injective (0 : Gap word)).height →
      (gapSegment order injective q).Within (gapSegment order injective p)

private theorem no_visible_ray_of_single_lower_component
    {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
    {order : WordDrawingOrder x height} {injective : Function.Injective height}
    (checked : check (drawWord x height) = true) {p g : Gap word}
    (pLow : (gapSegment order injective p).height < (gapSegment order injective g).height)
    (below : ∀ q : Gap word, (gapSegment order injective q).Within (gapSegment order injective g) →
      (gapSegment order injective q).height < (gapSegment order injective g).height →
      (gapSegment order injective q).Within (gapSegment order injective p)) :
    ∀ j, ¬ VisibleToGap x height j g := by
  intro j visible
  obtain ⟨lRun,rRun⟩ := adjacent_ray_runs j visible.1
  have lowLeft : (gapSegment order injective (leftTunnelColumn word j)).height <
      (gapSegment order injective g).height := by
    simpa only [Segment.height,gapSegment_height,lRun] using visible.2.2.1
  have lowRight : (gapSegment order injective (rightTunnelColumn word j)).height <
      (gapSegment order injective g).height := by
    simpa only [Segment.height,gapSegment_height,rRun] using visible.2.2.1
  obtain ⟨left,right,separated⟩ := visible_ceiling_joins_lower_components order injective checked visible
  have path := ConnectedBelow.trans (below _ left lowLeft) (below _ right lowRight).symm
  exact separated (path.mono (Nat.le_pred_of_lt pLow))

/-- A covered initial turn whose attaching gap can be exposed. -/
structure CoveredInitialTurnWithExposedChild {word : List Junction} {x : WordPoint word → Nat}
    {height : RunIndex word → Nat} (order : WordDrawingOrder x height)
    (injective : Function.Injective height) where
  covered : GapCovered x height (0 : Gap word)
  turn : Fin word.length
  atStart : turn.castSucc = 0
  isTurn : (word.get turn).switchWalls = false
  below : (gapSegment order injective turn.succ).height < (gapSegment order injective (0 : Gap word)).height
  inside : (gapSegment order injective turn.succ).Within (gapSegment order injective (0 : Gap word))
  attaches : ∀ q : Gap word,
    (gapSegment order injective turn.succ).Within (gapSegment order injective q) →
    (gapSegment order injective q).height < (gapSegment order injective (0 : Gap word)).height →
    AttachingGapCanBeExposed order injective turn.succ (gapSegment order injective q) 0

/-- The initial attaching gap may use inherited overlap comparisons
with the exterior ports on its folded side. -/
def CoveredInitialTurnWithExposedChild.PortsCompatible
    {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
    {order : WordDrawingOrder x height} {injective : Function.Injective height}
    {first : Bool} (shape : CoveredInitialTurnWithExposedChild order injective) (blocks : Blocks first x) : Prop :=
  ∀ q : Gap word,
    (gapSegment order injective shape.turn.succ).Within (gapSegment order injective q) →
    (gapSegment order injective q).height < (gapSegment order injective (0 : Gap word)).height →
    gapSegment order injective shape.turn.succ = gapSegment order injective q ∨
      ∀ (k : Fin word.length) (p : Gap word),
        blocks.index k.castSucc ≠ blocks.index k.succ → GapIncident p k →
        (gapSegment order injective p).Within (gapSegment order injective q) →
        k.val % 2 = 0 → p ≠ shape.turn.succ →
        GapOverlap x p shape.turn.succ ∧ height (gapRun word p) < height (gapRun word shape.turn.succ)

/-- A covered initial turn at a child root. -/
structure CoveredInitialTurnAtChildRoot {word : List Junction} {x : WordPoint word → Nat}
    {height : RunIndex word → Nat} (order : WordDrawingOrder x height)
    (injective : Function.Injective height) where
  covered : GapCovered x height (0 : Gap word)
  turn : Fin word.length
  atStart : turn.castSucc = 0
  isTurn : (word.get turn).switchWalls = false
  below : (gapSegment order injective turn.succ).height < (gapSegment order injective (0 : Gap word)).height
  inside : (gapSegment order injective turn.succ).Within (gapSegment order injective (0 : Gap word))
  attaches : ∀ q : Gap word,
    (gapSegment order injective turn.succ).Within (gapSegment order injective q) →
    (gapSegment order injective q).height < (gapSegment order injective (0 : Gap word)).height →
    gapSegment order injective turn.succ = gapSegment order injective q

/-- An uncovered initial turn whose attaching gap is the root of
its lower component. -/
structure UncoveredInitialTurnAtChildRoot {word : List Junction} {x : WordPoint word → Nat}
    {height : RunIndex word → Nat} (order : WordDrawingOrder x height)
    (injective : Function.Injective height) where
  head : Run
  tail : List Run
  drawing : drawWord x height = head :: tail
  unmarked : head.marks = []
  uncovered : ¬ GapCovered x height (0 : Gap word)
  turn : Fin word.length
  atStart : turn.castSucc = 0
  below : (gapSegment order injective turn.succ).height < (gapSegment order injective (0 : Gap word)).height
  inside : (gapSegment order injective turn.succ).Within (gapSegment order injective (0 : Gap word))
  attaches : ∀ q : Gap word,
    (gapSegment order injective turn.succ).Within (gapSegment order injective q) →
    (gapSegment order injective q).height < (gapSegment order injective (0 : Gap word)).height →
    gapSegment order injective turn.succ = gapSegment order injective q

set_option maxHeartbeats 1300000 in
/-- Transfer the order of an initial ceiling from the corresponding final ceiling. -/
private theorem Blocks.hasCheckedComponentOrder_of_initial_gap_from_reversal
    {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat} {first : Bool}
    (blocks : Blocks first x) {i : Fin (blocks.boundaries + 1)}
    {order : WordDrawingOrder x height} {injective : Function.Injective height}
    (checked : check (drawWord x height) = true)
    (top : ∀ a b : Gap word, blocks.index a = blocks.index b ↔
      topComponent checked (gapSegment order injective a) = topComponent checked (gapSegment order injective b))
    {head : Run} {tail : List Run} (drawing : drawWord x height = head :: tail)
    (gm : (0 : Gap word) ∈ blocks.columns i)
    (highest : ∀ {p}, p ∈ blocks.columns i → p ≠ 0 → height (gapRun word p) < height (gapRun word 0))
    (shape : head.marks ≠ [] ∨ UncoveredInitialGapWithEndpointSpan order injective ∨
      CoveredInitialTurnWithOneChild order injective ∨
      (∃ shape : CoveredInitialTurnWithExposedChild order injective, shape.PortsCompatible blocks) ∨
      Nonempty (UncoveredInitialTurnAtChildRoot order injective))
    (smaller : ∀ w : List Junction, w.length < word.length → CheckedComponentOrders w)
    (smallerParity : ∀ w : List Junction, w.length < word.length → CheckedSpanSides w) :
    blocks.HasCheckedComponentOrder order injective i := by
  obtain ⟨pre,last,bound,mirror,xs,hs,ord,inj,e,points,valid,output,read,marks,idx,pointData,gapData⟩ :=
    exists_indexed_reversal_geometry order injective checked drawing
  let short := RayDiagram.word (pre ++ [last])
  let seg := gapSegment order injective
  let rev := gapSegment ord inj
  let phase := tunnelPhase first word.get (Fin.last word.length)
  have length : short.length = word.length := by
    rw [show short = reverseWord word from read,reverseWord_length]
  have eEq (q : Gap word) : e q = reverseIndex (congrArg (·+1) length) q := by
    apply Fin.ext
    rw [idx,reverseIndex_val]
    omega
  let rj (j : Fin word.length) := reverseIndex length j
  have letters (j : Fin word.length) : short.get (rj j) = (word.get j).reverseTurn := by
    let k := (rj j).val
    have kj : k = word.length - (j.val + 1) := reverseIndex_val length j
    have bound : k < word.length := (rj j).isLt.trans_eq length
    have reverseRead : short[k]? = some ((word.get j).reverseTurn) := by
      rw [show short = reverseWord word from read,reverseWord,List.getElem?_map,List.getElem?_reverse bound,kj]
      have jEq : word.length - 1 - (word.length - (j.val + 1)) = j.val := by have := j.isLt; omega
      rw [jEq,List.getElem?_eq_getElem j.isLt]
      rfl
    exact Option.some.inj ((List.getElem?_eq_getElem (rj j).isLt).symm.trans reverseRead)
  have leftCut (j : Fin word.length) : e j.castSucc = (rj j).succ :=
    (eEq _).trans (reverseIndex_castSucc length j)
  have rightCut (j : Fin word.length) : e j.succ = (rj j).castSucc :=
    (eEq _).trans (reverseIndex_succ length j)
  have atEnd : e 0 = Fin.last short.length := Fin.ext ((idx 0).trans (Nat.sub_zero _ |>.trans length.symm))
  obtain ⟨_,_,spanLeft,spanRight,geometry⟩ := reversed_gap_span_parity (order := order) (ord := ord) (injective := injective)
    (inj := inj) 0 e points bound mirror pointData gapData
  have atStations : ∀ {s t}, IsStation short s → xs s = xs t → s = t :=
    drawWord_stations_separate_of_check ord valid
  obtain ⟨small,shortTop⟩ := exists_blocks phase ord inj atStations valid
  let b := small.index (e 0)
  have blockEq (p q : Gap word) : blocks.index p = blocks.index q ↔ small.index (e p) = small.index (e q) := by
    rw [top,shortTop,topComponent_eq_iff_common_container checked,topComponent_eq_iff_common_container valid]
    constructor
    · rintro ⟨s,pIn,qIn⟩
      obtain ⟨v,rfl⟩ := (gapSegment_bijective order injective).2 s
      exact ⟨rev (e v),((geometry p v).2).mpr pIn,((geometry q v).2).mpr qIn⟩
    · rintro ⟨s,pIn,qIn⟩
      obtain ⟨v,rfl⟩ := (gapSegment_bijective ord inj).2 s
      obtain ⟨u,rfl⟩ := e.surjective v
      exact ⟨seg u,((geometry p u).2).mp pIn,((geometry q u).2).mp qIn⟩
  have member (p : Gap word) : p ∈ blocks.columns i ↔ e p ∈ small.columns b := by
    rw [blocks.mem_columns,small.mem_columns,blocks.mem_columns.mp gm]
    exact blockEq 0 p
  have image : (blocks.columns i).map (reverseIndex (congrArg (·+1) length)).toEmbedding = small.columns b := by
    ext q
    obtain ⟨p,rfl⟩ := e.surjective q
    rw [eEq p]
    exact Finset.mem_map' (reverseIndex (congrArg (·+1) length)).toEmbedding |>.trans (eEq p ▸ member p)
  have heightEq (p : Gap word) : hs (gapRun short (e p)) = height (gapRun word p) := by
    simpa only [Segment.height,gapSegment_height] using (gapData p).1
  have rootMem : Fin.last short.length ∈ small.columns b := atEnd ▸ (member 0).mp gm
  have rootMax {q : Gap short} (qm : q ∈ small.columns b) (ne : q ≠ Fin.last short.length) :
      hs (gapRun short q) < hs (gapRun short (Fin.last short.length)) := by
    obtain ⟨p,rfl⟩ := e.surjective q
    rw [← atEnd,heightEq,heightEq]
    exact highest ((member p).mpr qm) (fun eq => ne (eq ▸ atEnd))
  have shortOrders (w : List Junction) (len : w.length < short.length) := smaller w (len.trans_eq length)
  have shortSpans (w : List Junction) (len : w.length < short.length) := smallerParity w (len.trans_eq length)
  obtain ⟨reverseOrder,reverseEncloses,_⟩ : small.HasCheckedComponentOrder ord inj b := by
    by_cases marked : last.marks ≠ []
    · have lastMarks := (List.dropLast_append_getLast marked).symm
      exact small.hasCheckedComponentOrder_of_marked_final_gap atStations valid shortTop output lastMarks
        rootMem (@rootMax) shortOrders shortSpans
    · have unmarked := not_not.mp marked
      have initial := shape.resolve_left (not_not.mpr (marks.mp unmarked))
      have positive : 0 < word.length :=
        initial.elim UncoveredInitialGapWithEndpointSpan.positive (fun rest =>
          rest.elim CoveredInitialTurnWithOneChild.positive (fun anchored => anchored.elim
            (fun ⟨rooted,_⟩ => Nat.zero_lt_of_lt rooted.turn.isLt)
            (fun ⟨rooted⟩ => Nat.zero_lt_of_lt rooted.turn.isLt)))
      have nonempty : pre ≠ [] := by
        intro empty
        subst pre
        have zero : short.length = 0 := by simp [short,RayDiagram.word,unmarked]
        omega
      have shorter : (RayDiagram.word pre).length < short.length := by
        have reads := word_snoc_unmarked pre.dropLast (pre.getLast nonempty) last unmarked
        rw [List.dropLast_append_getLast nonempty] at reads
        change (RayDiagram.word pre).length < (RayDiagram.word (pre ++ [last])).length
        rw [reads,List.length_append,List.length_singleton]
        exact Nat.lt_succ_self _
      rcases initial with ⟨_,uncovered,left,right,attach⟩ | covering | available | beforeRay
      · have revUncovered : ¬ GapCovered xs hs (Fin.last short.length) := by
          rw [← atEnd]
          exact fun cov => uncovered ((gapCovered_iff_of_reversal_geometry order injective ord inj
            0 e bound mirror gapData).mp cov)
        have both : (rev (e 0)).spanLeft = (rev (e 0)).left ∧
            (rev (e 0)).spanRight = (rev (e 0)).right := by
          have edges : ((rev (e 0)).left,(rev (e 0)).right) =
              if mirror then (bound-(seg 0).right,bound-(seg 0).left) else ((seg 0).left,(seg 0).right) :=
            (gapData 0).2.2.2
          rw [left,right] at spanLeft spanRight
          cases mirror <;>
            simp only [ite_true,Bool.false_eq_true,ite_false,Prod.mk.injEq] at edges spanLeft spanRight
          all_goals exact ⟨spanLeft.trans edges.1.symm,spanRight.trans edges.2.symm⟩
        rw [atEnd] at both
        have attaching (p : Gap short) (lower : LowerComponent (rev (Fin.last short.length)))
            (before : p.val + 1 = short.length) (inside : (rev p).Within lower.val.ofBelowHeight) :
            AttachingGapCanBeExposed ord inj p lower.val.ofBelowHeight (p.val % 2) := by
          obtain ⟨q,rfl⟩ := e.surjective p
          obtain ⟨s,atS⟩ := (gapSegment_bijective ord inj).2 lower.val.ofBelowHeight
          obtain ⟨t,rfl⟩ := e.surjective s
          have qFirst : q.val = 1 := by
            rw [idx,length] at before
            have := q.isLt
            omega
          have under := (geometry q t).2.mp (atS.symm ▸ inside)
          have low : (gapSegment ord inj (e t)).height < (gapSegment ord inj (e 0)).height := by
            rw [atS,atEnd]
            exact (mem_belowHeight.mp lower.val.runMem).2
          rw [(gapData t).1,(gapData 0).1] at low
          rcases attach q t qFirst under low with atRoot | exposed
          · have qt : q = t := gapSegment_injective order injective atRoot
            exact Or.inl (qt.symm ▸ atS)
          · apply Or.inr
            intro j left right sameSide
            obtain ⟨k,rfl⟩ := (reverseIndex length).surjective j
            have atL : (rev (e k.castSucc)).Within (gapSegment ord inj (e t)) := by
              rw [leftCut,atS]
              exact right
            have atR : (rev (e k.succ)).Within (gapSegment ord inj (e t)) := by
              rw [rightCut,atS]
              exact left
            have pos := reverseIndex_val length k
            have bound := k.isLt
            have atLast := before.trans length
            change (reverseIndex length k).val % 2 = (e q).val % 2 at sameSide
            apply exposed k ((geometry _ _).2.mp atL) ((geometry _ _).2.mp atR)
            omega
        exact small.hasCheckedComponentOrder_of_uncovered_unmarked_final_with_endpoint_span
          atStations valid shortTop output nonempty unmarked rootMem (@rootMax) revUncovered both.1 both.2
          attaching (shortOrders _ shorter) (shortSpans _ shorter)
      · have revCovered : GapCovered xs hs (Fin.last short.length) := by
          rw [← atEnd]
          exact (gapCovered_iff_of_reversal_geometry order injective ord inj 0 e bound mirror gapData).mpr
            covering.covered
        have transport (p : Gap short) (before : p.val + 1 = short.length) :
            (rev p).height < (rev (Fin.last short.length)).height ∧
            ∀ q : Gap short, (rev q).Within (rev (Fin.last short.length)) →
              (rev q).height < (rev (Fin.last short.length)).height → (rev q).Within (rev p) := by
          obtain ⟨q,rfl⟩ := e.surjective p
          have atOne : q.val = 1 := by
            rw [idx,length] at before
            have := q.isLt
            omega
          obtain ⟨low,inside⟩ := covering.attached q atOne
          have level (p : Gap word) : (rev (e p)).height = (seg p).height := (gapData p).1
          rw [← atEnd,level,level]
          refine ⟨low,?_⟩
          intro r under strictly
          obtain ⟨s,rfl⟩ := e.surjective r
          simp only [level] at strictly
          exact (geometry s q).2.mpr (inside s ((geometry s 0).2.mp under) strictly)
        let p : Gap short := ⟨short.length - 1, by have := positive; omega⟩
        have atPrefix : p.val + 1 = short.length := by
          change short.length - 1 + 1 = short.length
          omega
        obtain ⟨oneLow,oneChild⟩ := transport p atPrefix
        have noVisible := no_visible_ray_of_single_lower_component valid oneLow oneChild
        obtain ⟨n,⟨chain⟩⟩ := exists_covered_ceiling_chain ord inj atStations valid revCovered
        have zero : n = 0 := Nat.eq_zero_of_not_pos (fun pos => noVisible _ (chain.ray ⟨0,pos⟩).property)
        subst n
        have columns := small.columns_eq_insert_lowerColumns chain valid shortTop rootMem (@rootMax)
        have revTop := (small.highest_gap_eq_top_root valid shortTop rootMem (@rootMax)).symm ▸
          (topComponent valid (rev (Fin.last short.length))).property
        have span := spanSidesOpposite_of_covered_unmarked_final atStations valid output nonempty unmarked
          revTop revCovered shortSpans
        apply small.hasCheckedComponentOrder_of_covered_final_turn_with_one_child atStations valid shortTop
          output nonempty unmarked chain columns _ (shortOrders _ shorter) span
        intro q before r own ne
        obtain ⟨_,inside⟩ := transport q before
        have retained := (chain.mem_lowerColumns_iff_within valid).mp (chain.mem_lowerColumns.mpr ⟨0,own⟩)
        have within := inside r retained.2 retained.1
        have less := lt_of_le_of_ne within.height_le (fun eq =>
          ne (gapSegment_injective ord inj (within.eq_of_height_eq valid eq)))
        simpa only [rev,Segment.height,gapSegment_height] using less
      · obtain ⟨rooted,fits⟩ := available
        have covered : GapCovered xs hs (Fin.last short.length) := by
          rw [← atEnd]
          exact (gapCovered_iff_of_reversal_geometry order injective ord inj 0 e bound mirror gapData).mpr
            rooted.covered
        let turn := rj rooted.turn
        have final : turn.succ = Fin.last short.length := by
          change (rj rooted.turn).succ = Fin.last short.length
          rw [← leftCut,rooted.atStart,atEnd]
        have isTurn : (short.get turn).switchWalls = false := by
          rw [show turn = rj rooted.turn from rfl,letters,Junction.switchWalls_reverseTurn]
          exact rooted.isTurn
        have under : (rev (e rooted.turn.succ)).Within (rev (Fin.last short.length)) :=
          atEnd ▸ (geometry _ _).2.mpr rooted.inside
        have low : (rev (e rooted.turn.succ)).height < (rev (Fin.last short.length)).height := by
          rw [← atEnd,(gapData _).1,(gapData 0).1]
          exact rooted.below
        obtain ⟨lower,attaches,hit⟩ := Segment.exists_lower_component_of_within valid under
          (fun eq => low.ne (congrArg Segment.height eq))
        have withinRoof : lower.val.ofBelowHeight.Within (rev (Fin.last short.length)) := by
          obtain ⟨s,mem,overlap⟩ := (contact_iff_span_overlap valid lower.val).mpr hit
          exact (connects_to_highest_iff_contact valid).mpr
            ⟨s,mem.symm.mono (Nat.le_pred_of_lt (mem_belowHeight.mp lower.val.runMem).2),overlap⟩
        obtain ⟨q,atQ⟩ := (gapSegment_bijective ord inj).2 lower.val.ofBelowHeight
        obtain ⟨t,rfl⟩ := e.surjective q
        have inChild : (seg rooted.turn.succ).Within (seg t) :=
          (geometry _ _).2.mp (atQ.symm ▸ attaches)
        have below : (seg t).height < (seg 0).height := by
          rw [← (gapData t).1,← (gapData 0).1,atQ,atEnd]
          exact (mem_belowHeight.mp lower.val.runMem).2
        have page (k : Fin word.length) :
            (rj k).val % 2 = turn.val % 2 ↔ k.val % 2 = 0 := by
          have start : rooted.turn.val = 0 := congrArg Fin.val rooted.atStart
          have p := reverseIndex_val length k
          have q := reverseIndex_val length rooted.turn
          have bound := k.isLt
          change (rj k).val % 2 = (rj rooted.turn).val % 2 ↔ _
          change (rj k).val = _ at p
          change (rj rooted.turn).val = _ at q
          omega
        have eqPort : e rooted.turn.succ = turn.castSucc := rightCut rooted.turn
        have rootEq (atRoot : seg rooted.turn.succ = seg t) : rev turn.castSucc = lower.val.ofBelowHeight := by
          rw [← eqPort,gapSegment_injective order injective atRoot]
          exact atQ
        have exposed : AttachingGapCanBeExposed ord inj turn.castSucc lower.val.ofBelowHeight (turn.val % 2) := by
          rcases rooted.attaches t inChild below with atRoot | unused
          · exact Or.inl (rootEq atRoot)
          · right
            intro j left right same
            obtain ⟨k,rfl⟩ := (reverseIndex length).surjective j
            rw [← atQ,← leftCut] at right
            rw [← atQ,← rightCut] at left
            exact unused k ((geometry _ _).2.mp right) ((geometry _ _).2.mp left) ((page k).mp same)
        let frame : CoveredFinalTurnWithExposedChild ord inj :=
          ⟨pre,last,output,nonempty,unmarked,covered,turn,final,isTurn,lower,withinRoof,
            eqPort ▸ attaches,exposed⟩
        apply frame.assemble atStations valid shortTop rootMem (@rootMax) _ shortOrders
        rcases fits t inChild below with atRoot | direct
        · exact Or.inl (rootEq atRoot)
        · right
          intro j p cross inc own same ne
          obtain ⟨k,rfl⟩ := (reverseIndex length).surjective j
          obtain ⟨q,rfl⟩ := e.surjective p
          have crossing : blocks.index k.castSucc ≠ blocks.index k.succ := by
            intro eq
            exact cross (by
              rw [← rightCut,← leftCut]
              exact (blockEq _ _).mp eq.symm)
          have incident : GapIncident q k := by
            rcases inc with l | r
            · exact Or.inr (e.injective (l.trans (rightCut k).symm))
            · exact Or.inl (e.injective (r.trans (leftCut k).symm))
          have within : (seg q).Within (seg t) := (geometry q t).2.mp (atQ.symm ▸ own)
          have different : q ≠ rooted.turn.succ := fun eq => ne (eq ▸ eqPort)
          obtain ⟨overlap,levels⟩ := direct k q crossing incident within ((page k).mp same) different
          rw [← eqPort,heightEq,heightEq]
          exact ⟨(geometry _ _).1.mpr overlap,levels⟩
      · obtain ⟨rooted⟩ := beforeRay
        have uncovered : ¬ GapCovered xs hs (Fin.last short.length) := by
          rw [← atEnd]
          exact fun covered => rooted.uncovered
            ((gapCovered_iff_of_reversal_geometry order injective ord inj 0 e bound mirror gapData).mp covered)
        obtain ⟨cut⟩ := small.exists_ceiling_cut_of_uncovered ord rootMem uncovered (fun _ => rootMax)
        have final : (rj rooted.turn).succ = Fin.last short.length := by
          rw [← leftCut,rooted.atStart,atEnd]
        have kind : (word.get rooted.turn).switchWalls = false := by
          cases ray : (word.get rooted.turn).switchWalls
          · rfl
          · have sameRun := ray_same_run rooted.turn ray
            have low := rooted.below
            rw [← rooted.atStart] at low
            simp only [Segment.height,gapSegment_height,← sameRun] at low
            exact (lt_irrefl _ low).elim
        have isTurn : (short.get (rj rooted.turn)).switchWalls = false := by
          rw [letters,Junction.switchWalls_reverseTurn,kind]
        obtain ⟨lower,root,inside⟩ := reversed_lower_component_at_root valid e atEnd
          (fun q => (gapData q).1) (fun a b => (geometry a b).2)
          rooted.below rooted.inside rooted.attaches
        rw [rightCut] at root
        let frame : UncoveredFinalTurnWithChild ord inj :=
          ⟨cut,rj rooted.turn,final,isTurn,lower,inside,root ▸ Within.refl _⟩
        let shape : FinalTurnWithExposedChildPhase ord inj :=
          ⟨frame,pre,last,output,nonempty,unmarked,Or.inl root⟩
        exact shape.assemble atStations valid shortTop rootMem (@rootMax) (Or.inr root) shortOrders
  obtain ⟨old,coordinates,exposure⟩ := PartialWallOrder.exists_of_reversed_read length letters image reverseOrder.order
  have coord (p : Wall word.length) : old.coord p = reverseOrder.order.coord (p.1,e p.2) := by
    rw [coordinates,eEq p.2]
  let result : blocks.LocalWallOrder height i := ⟨old,by
    intro p q pm qm ov low
    have inside := reverseOrder.contains ((member p).mp pm) ((member q).mp qm) ((geometry p q).1.mpr ov)
      (by rw [heightEq,heightEq]; exact low)
    simpa only [coordinateInterval,coord] using inside,by
    intro j cross p incident pm a
    have cut : small.index (rj j).castSucc ≠ small.index (rj j).succ := by
      intro eq
      apply cross
      apply (blockEq _ _).mpr
      rw [leftCut,rightCut]
      exact eq.symm
    have invIncident : e p = (rj j).castSucc ∨ e p = (rj j).succ := by
      rcases incident with rfl | rfl
      · exact Or.inr (leftCut j)
      · exact Or.inl (rightCut j)
    have wallFree := reverseOrder.exposed cut invIncident ((member p).mp pm) a
    exact exposure j (a,p) (eEq p ▸ wallFree)⟩
  have reversedTop := (small.highest_gap_eq_top_root valid shortTop rootMem (@rootMax)).symm ▸
    (topComponent valid (rev (Fin.last short.length))).property
  have enclosed (p : Gap word) (pm : p ∈ blocks.columns i) (ne : p ≠ 0) :
      InsideTunnel (coordinateInterval result.order.coord p) (coordinateInterval result.order.coord 0) := by
    have inside := reverseEncloses ((member p).mp pm) rootMem (fun eq => ne (e.injective (eq.trans atEnd.symm)))
      reversedTop
    rw [← atEnd] at inside
    change InsideTunnel (coordinateInterval old.coord p) (coordinateInterval old.coord 0)
    simpa only [coordinateInterval,coord] using inside
  have span := spanSidesOpposite_of_check order injective checked (0 : Gap word)
  apply blocks.hasCheckedComponentOrder_of_outermost top gm (@highest) result enclosed
  intro j k cj ck entering exiting same
  have lo := (blocks.span_edges_at_interfaces checked top gm (@highest) cj).1 entering
  have hi := (blocks.span_edges_at_interfaces checked top gm (@highest) ck).2 exiting
  have parity := span (markerPoint j) (markerPoint k) lo.symm hi.symm
  change (j.val + 1) % 2 ≠ (k.val + 1) % 2 at parity
  exact parity (by omega)

/-- A marked initial gap inherits the order of the reversed final gap. -/
theorem Blocks.hasCheckedComponentOrder_of_marked_initial_gap
    {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat} {first : Bool}
    (blocks : Blocks first x) {i : Fin (blocks.boundaries + 1)}
    {order : WordDrawingOrder x height} {injective : Function.Injective height}
    (checked : check (drawWord x height) = true)
    (top : ∀ a b : Gap word, blocks.index a = blocks.index b ↔
      topComponent checked (gapSegment order injective a) = topComponent checked (gapSegment order injective b))
    {head : Run} {tail : List Run} (drawing : drawWord x height = head :: tail)
    (marked : head.marks ≠ []) (gm : (0 : Gap word) ∈ blocks.columns i)
    (highest : ∀ {p}, p ∈ blocks.columns i → p ≠ 0 → height (gapRun word p) < height (gapRun word 0))
    (smaller : ∀ w : List Junction, w.length < word.length → CheckedComponentOrders w)
    (smallerParity : ∀ w : List Junction, w.length < word.length → CheckedSpanSides w) :
    blocks.HasCheckedComponentOrder order injective i :=
  blocks.hasCheckedComponentOrder_of_initial_gap_from_reversal checked top drawing gm highest
    (Or.inl marked) smaller smallerParity

theorem UncoveredInitialGapWithEndpointSpan.assemble
    {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
    {first : Bool} {blocks : Blocks first x} {i : Fin (blocks.boundaries + 1)}
    {order : WordDrawingOrder x height} {injective : Function.Injective height}
    (shape : UncoveredInitialGapWithEndpointSpan order injective)
    (checked : check (drawWord x height) = true)
    (top : ∀ a b : Gap word, blocks.index a = blocks.index b ↔
      topComponent checked (gapSegment order injective a) = topComponent checked (gapSegment order injective b))
    (gm : (0 : Gap word) ∈ blocks.columns i)
    (highest : ∀ {p}, p ∈ blocks.columns i → p ≠ 0 → height (gapRun word p) < height (gapRun word 0))
    (smaller : ∀ w : List Junction, w.length < word.length → CheckedComponentOrders w)
    (smallerParity : ∀ w : List Junction, w.length < word.length → CheckedSpanSides w) :
    blocks.HasCheckedComponentOrder order injective i := by
  have nonempty : drawWord x height ≠ [] := by
    intro empty
    simp [empty,check,simpleCenterline] at checked
  obtain ⟨head,tail,drawing⟩ := List.exists_cons_of_ne_nil nonempty
  exact blocks.hasCheckedComponentOrder_of_initial_gap_from_reversal checked top drawing gm highest
    (Or.inr (Or.inl shape)) smaller smallerParity

theorem CoveredInitialTurnWithOneChild.assemble
    {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
    {first : Bool} {blocks : Blocks first x} {i : Fin (blocks.boundaries + 1)}
    {order : WordDrawingOrder x height} {injective : Function.Injective height}
    (shape : CoveredInitialTurnWithOneChild order injective)
    (checked : check (drawWord x height) = true)
    (top : ∀ a b : Gap word, blocks.index a = blocks.index b ↔
      topComponent checked (gapSegment order injective a) = topComponent checked (gapSegment order injective b))
    (gm : (0 : Gap word) ∈ blocks.columns i)
    (highest : ∀ {p}, p ∈ blocks.columns i → p ≠ 0 → height (gapRun word p) < height (gapRun word 0))
    (smaller : ∀ w : List Junction, w.length < word.length → CheckedComponentOrders w)
    (smallerParity : ∀ w : List Junction, w.length < word.length → CheckedSpanSides w) :
    blocks.HasCheckedComponentOrder order injective i := by
  have nonempty : drawWord x height ≠ [] := by
    intro empty
    simp [empty,check,simpleCenterline] at checked
  obtain ⟨head,tail,drawing⟩ := List.exists_cons_of_ne_nil nonempty
  exact blocks.hasCheckedComponentOrder_of_initial_gap_from_reversal checked top drawing gm highest
    (Or.inr (Or.inr (Or.inl shape))) smaller smallerParity

theorem CoveredInitialTurnWithExposedChild.assemble
    {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
    {first : Bool} {blocks : Blocks first x} {i : Fin (blocks.boundaries + 1)}
    {order : WordDrawingOrder x height} {injective : Function.Injective height}
    (shape : CoveredInitialTurnWithExposedChild order injective)
    (checked : check (drawWord x height) = true)
    (top : ∀ a b : Gap word, blocks.index a = blocks.index b ↔
      topComponent checked (gapSegment order injective a) = topComponent checked (gapSegment order injective b))
    (gm : (0 : Gap word) ∈ blocks.columns i)
    (highest : ∀ {p}, p ∈ blocks.columns i → p ≠ 0 → height (gapRun word p) < height (gapRun word 0))
    (fits : shape.PortsCompatible blocks)
    (smaller : ∀ w : List Junction, w.length < word.length → CheckedComponentOrders w)
    (smallerParity : ∀ w : List Junction, w.length < word.length → CheckedSpanSides w) :
    blocks.HasCheckedComponentOrder order injective i := by
  have nonempty : drawWord x height ≠ [] := by
    intro empty
    simp [empty,check,simpleCenterline] at checked
  obtain ⟨head,tail,drawing⟩ := List.exists_cons_of_ne_nil nonempty
  exact blocks.hasCheckedComponentOrder_of_initial_gap_from_reversal checked top drawing gm highest
    (Or.inr (Or.inr (Or.inr (Or.inl ⟨shape,fits⟩)))) smaller smallerParity

theorem CoveredInitialTurnAtChildRoot.assemble
    {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
    {first : Bool} {blocks : Blocks first x} {i : Fin (blocks.boundaries + 1)}
    {order : WordDrawingOrder x height} {injective : Function.Injective height}
    (shape : CoveredInitialTurnAtChildRoot order injective)
    (checked : check (drawWord x height) = true)
    (top : ∀ a b : Gap word, blocks.index a = blocks.index b ↔
      topComponent checked (gapSegment order injective a) = topComponent checked (gapSegment order injective b))
    (gm : (0 : Gap word) ∈ blocks.columns i)
    (highest : ∀ {p}, p ∈ blocks.columns i → p ≠ 0 → height (gapRun word p) < height (gapRun word 0))
    (smaller : ∀ w : List Junction, w.length < word.length → CheckedComponentOrders w)
    (smallerParity : ∀ w : List Junction, w.length < word.length → CheckedSpanSides w) :
    blocks.HasCheckedComponentOrder order injective i := by
  let exposed : CoveredInitialTurnWithExposedChild order injective :=
    ⟨shape.covered,shape.turn,shape.atStart,shape.isTurn,shape.below,shape.inside,
      fun q own low => Or.inl (shape.attaches q own low)⟩
  exact exposed.assemble checked top gm highest
    (fun q own low => Or.inl (shape.attaches q own low)) smaller smallerParity

/-- Reverse the word to assemble an uncovered initial turn at its
child root. -/
theorem UncoveredInitialTurnAtChildRoot.assemble
    {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat} {first : Bool}
    {blocks : Blocks first x} {i : Fin (blocks.boundaries + 1)}
    {order : WordDrawingOrder x height} {injective : Function.Injective height}
    (shape : UncoveredInitialTurnAtChildRoot order injective)
    (checked : check (drawWord x height) = true)
    (top : ∀ a b : Gap word, blocks.index a = blocks.index b ↔
      topComponent checked (gapSegment order injective a) = topComponent checked (gapSegment order injective b))
    (gm : (0 : Gap word) ∈ blocks.columns i)
    (highest : ∀ {p}, p ∈ blocks.columns i → p ≠ 0 → height (gapRun word p) < height (gapRun word 0))
    (smaller : ∀ w : List Junction, w.length < word.length → CheckedComponentOrders w)
    (smallerParity : ∀ w : List Junction, w.length < word.length → CheckedSpanSides w) :
    blocks.HasCheckedComponentOrder order injective i :=
  blocks.hasCheckedComponentOrder_of_initial_gap_from_reversal checked top shape.drawing gm (@highest)
    (Or.inr (Or.inr (Or.inr (Or.inr ⟨shape⟩)))) smaller smallerParity

/-- Reverse the word to assemble an uncovered initial turn at a ray-visible
child root. -/
theorem InitialTurnBeforeRay.assemble
    {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat} {first : Bool}
    {blocks : Blocks first x} {i : Fin (blocks.boundaries + 1)}
    {order : WordDrawingOrder x height} {injective : Function.Injective height}
    (shape : InitialTurnBeforeRay order injective)
    (checked : check (drawWord x height) = true)
    (top : ∀ a b : Gap word, blocks.index a = blocks.index b ↔
      topComponent checked (gapSegment order injective a) = topComponent checked (gapSegment order injective b))
    (gm : (0 : Gap word) ∈ blocks.columns i)
    (highest : ∀ {p}, p ∈ blocks.columns i → p ≠ 0 → height (gapRun word p) < height (gapRun word 0))
    (smaller : ∀ w : List Junction, w.length < word.length → CheckedComponentOrders w)
    (smallerParity : ∀ w : List Junction, w.length < word.length → CheckedSpanSides w) :
    blocks.HasCheckedComponentOrder order injective i := by
  let rooted : UncoveredInitialTurnAtChildRoot order injective :=
    ⟨shape.head,shape.tail,shape.drawing,shape.unmarked,shape.uncovered,shape.turn,
      shape.atStart,shape.below,shape.inside,shape.attaches⟩
  exact rooted.assemble checked top gm (@highest) smaller smallerParity

/-- A covered gap after a marker of a maximal final run can use the
orders of the shorter prefix. Its incident cuts are rays and the
incoming turn to the final run attaches to a different component. -/
theorem Blocks.hasCheckedComponentOrder_of_covered_later_gap_on_maximal_final_run
    {pre : List Run} {r : Run} {first : Bool}
    {x : WordPoint (RayDiagram.word (pre ++ [r])) → Nat}
    {height : RunIndex (RayDiagram.word (pre ++ [r])) → Nat}
    (blocks : Blocks first x) {i : Fin (blocks.boundaries + 1)}
    {order : WordDrawingOrder x height} {injective : Function.Injective height}
    (stations : ∀ {s t}, IsStation (RayDiagram.word (pre ++ [r])) s → x s = x t → s = t)
    (checked : check (drawWord x height) = true)
    (top : ∀ a b : Gap (RayDiagram.word (pre ++ [r])), blocks.index a = blocks.index b ↔
      topComponent checked (gapSegment order injective a) = topComponent checked (gapSegment order injective b))
    (drawing : drawWord x height = pre ++ [r]) (nonempty : pre ≠ [])
    {g : Gap (RayDiagram.word (pre ++ [r]))}
    {m : Nat} (chain : CoveredCeilingChain order injective g m)
    (covered : GapCovered x height g)
    (gm : g ∈ blocks.columns i)
    (maximal : ∀ s : Segment (pre ++ [r]), s.run = r → s.IsTop)
    (atRun : (gapSegment order injective g).run = r)
    (late : (RayDiagram.word pre).length + 1 < g.val)
    (smaller : CheckedComponentOrders (RayDiagram.word pre)) :
    blocks.HasCheckedComponentOrder order injective i := by
  let word := RayDiagram.word (pre ++ [r])
  let seg := gapSegment order injective
  have whole : check (pre ++ [r]) = true := drawing ▸ checked
  have transported (p : Gap word) : cast (congrArg Segment drawing) (seg p) = Segment.ofColumn whole p := by
    rw [CeilingCut.cast_gapSegment_eq_ofColumn order injective whole drawing p]
    congr 1
  have runCast {source target : List Run} (eq : source = target) (s : Segment source) :
      (cast (congrArg Segment eq) s).run = s.run := by cases eq; rfl
  have run : (Segment.ofColumn whole g).run = r :=
    (congrArg Segment.run (transported g)).symm.trans ((runCast drawing (seg g)).trans atRun)
  have roofTop : (seg g).IsTop := by
    have preserves {src dst : List Run} (eq : src = dst) (s : Segment src) :
        (cast (congrArg Segment eq) s).IsTop ↔ s.IsTop := by cases eq; rfl
    apply (preserves drawing _).mp
    exact maximal _ ((runCast drawing (seg g)).trans atRun)
  have highest {p : Gap word} (pm : p ∈ blocks.columns i) (ne : p ≠ g) :
      height (gapRun word p) < height (gapRun word g) := by
    have same := (top p g).mp ((blocks.mem_columns.mp pm).symm.trans (blocks.mem_columns.mp gm))
    have contains := within_topComponent checked (seg p)
    have roof : topComponent checked (seg g) = ⟨seg g,roofTop⟩ :=
      topComponent_eq_of_within checked (Within.refl _)
    rw [same,roof] at contains
    have low := lt_of_le_of_ne contains.height_le
      (fun eq => ne (gapSegment_injective order injective (contains.eq_of_height_eq checked eq)))
    simpa only [seg,Segment.height,gapSegment_height] using low
  have columns := blocks.columns_eq_insert_lowerColumns chain checked top gm highest
  let firstCut : Fin word.length := ⟨(RayDiagram.word pre).length, by
    change (RayDiagram.word pre).length < (RayDiagram.word (pre ++ [r])).length
    have := g.isLt
    omega⟩
  have firstRun := (Segment.ofColumn_first_of_final_run nonempty whole firstCut.succ rfl).1
  have runFirst : (seg firstCut.succ).height = (seg g).height := by
    change (seg firstCut.succ).run.height = (seg g).run.height
    rw [atRun, ← runCast drawing (seg firstCut.succ), transported, firstRun]
  have noAttaching (t : Fin (m + 1)) (p : Gap word) (own : chain.Owns t p)
      (before : p.val = (RayDiagram.word pre).length) : False := by
    have eq : p = firstCut.castSucc := Fin.ext before
    subst p
    have pm := chain.mem_lowerColumns.mpr ⟨t,own⟩
    have inBlock : firstCut.castSucc ∈ blocks.columns i := columns.symm ▸ Finset.mem_insert_of_mem pm
    have low := ((chain.mem_lowerColumns_iff_within checked).mp pm).1
    have turn : (word.get firstCut).switchWalls = false := by
      apply Bool.eq_false_iff.mpr
      intro ray
      have equal := congrArg height (ray_same_run firstCut ray)
      have same : (seg firstCut.castSucc).height = (seg firstCut.succ).height := by
        simpa only [seg,Segment.height,gapSegment_height] using equal
      exact low.ne (same.trans runFirst)
    have atBlock := blocks.overlaps (RayStationStack.incident_gaps_overlap_of_turn order turn)
    have other := blocks.mem_columns.mpr ((blocks.mem_columns.mp inBlock).trans atBlock)
    have distinct : firstCut.succ ≠ g := fun h => late.ne (congrArg Fin.val h)
    have lt := highest other distinct
    exact lt.ne (by simpa only [seg,Segment.height,gapSegment_height] using runFirst)
  have parity (t : Fin (m + 1)) : (chain.component t).val.val.ofBelowHeight.SpanSidesOpposite := by
    obtain ⟨q,atQ⟩ := (gapSegment_bijective order injective).2 (chain.component t).val.val.ofBelowHeight
    exact atQ ▸ spanSidesOpposite_of_check order injective checked q
  let opposite := chain.opposite_contacts_of_child_span_parity parity
  obtain ⟨children⟩ := chain.exists_child_orders_of_maximal_final_run (first := first) stations checked drawing whole nonempty
    run maximal opposite (fun t p own before => (noAttaching t p own before).elim) smaller
  have read := word_snoc_run pre.dropLast (pre.getLast nonempty) r
  rw [List.dropLast_append_getLast nonempty] at read
  have rays (j : Fin word.length) (after : (RayDiagram.word pre).length < j.val) :
      (word.get j).switchWalls = true := by
    have enough : (RayDiagram.word pre ++ [if r.height < (pre.getLast nonempty).height then
      Junction.east else .west]).length ≤ j.val := by simp; omega
    have mem := (List.getElem?_eq_getElem j.isLt).symm
    change some (word.get j) = word[j.val]? at mem
    have item := congrArg (fun w : List Junction => w[j.val]?) read
    change word[j.val]? = _ at item
    rw [List.getElem?_append_right enough,List.getElem?_map] at item
    obtain ⟨mark,_,eq⟩ := Option.map_eq_some_iff.mp (item.symm.trans mem.symm)
    rw [← eq]
    split <;> rfl
  have noCut (j : Fin word.length) : ¬ IncidentCut chain.lowerColumns g j := by
    rintro (⟨atG,pm⟩ | ⟨atG,pm⟩)
    · have eq : j.val = g.val := congrArg Fin.val atG
      have equal := congrArg height (ray_same_run j (rays j (by omega)))
      rw [atG] at equal
      exact ((chain.mem_lowerColumns_iff_within checked).mp pm).1.ne
        (by simpa only [Segment.height,gapSegment_height] using equal.symm)
    · have eq : j.val + 1 = g.val := congrArg Fin.val atG
      have equal := congrArg height (ray_same_run j (rays j (by omega)))
      rw [atG] at equal
      exact ((chain.mem_lowerColumns_iff_within checked).mp pm).1.ne
        (by simpa only [Segment.height,gapSegment_height] using equal)
  obtain ⟨result,enclosed,exterior⟩ :=
    blocks.exists_local_order_of_covered_ceiling_with_span_parity chain stations checked covered
      top columns noCut parity children
  exact blocks.hasCheckedComponentOrder_of_outermost top gm highest result
    (fun p pm ne => enclosed p ((Finset.mem_insert.mp (columns ▸ pm)).resolve_left ne)) exterior

/-- A covered gap on the final run, strictly after its entering turn
and first marker, with every gap of that run maximal. -/
structure CoveredLaterGapOnMaximalFinalRun
    {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
    (order : WordDrawingOrder x height) (injective : Function.Injective height) (g : Gap word) where
  prefixRuns : List Run
  last : Run
  drawing : drawWord x height = prefixRuns ++ [last]
  nonempty : prefixRuns ≠ []
  maximal : ∀ s : Segment (prefixRuns ++ [last]), s.run = last → s.IsTop
  atRun : (gapSegment order injective g).run = last
  later : (RayDiagram.word prefixRuns).length + 1 < g.val
  covered : GapCovered x height g

theorem CoveredLaterGapOnMaximalFinalRun.assemble
    {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
    {first : Bool} {blocks : Blocks first x} {i : Fin (blocks.boundaries + 1)}
    {order : WordDrawingOrder x height} {injective : Function.Injective height} {g : Gap word}
    (shape : CoveredLaterGapOnMaximalFinalRun order injective g)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true)
    (top : ∀ a b : Gap word, blocks.index a = blocks.index b ↔
      topComponent checked (gapSegment order injective a) = topComponent checked (gapSegment order injective b))
    (gm : g ∈ blocks.columns i)
    (smaller : ∀ short : List Junction, short.length < word.length → CheckedComponentOrders short) :
    blocks.HasCheckedComponentOrder order injective i := by
  obtain ⟨pre,last,drawing,nonempty,maximal,atRun,late,covered⟩ := shape
  have read := (word_drawWord_of_order order).symm.trans (congrArg RayDiagram.word drawing)
  subst word
  obtain ⟨_,⟨chain⟩⟩ := exists_covered_ceiling_chain order injective stations checked covered
  apply blocks.hasCheckedComponentOrder_of_covered_later_gap_on_maximal_final_run stations checked top
    drawing nonempty chain covered gm maximal atRun late
  apply smaller
  have split := word_snoc_run pre.dropLast (pre.getLast nonempty) last
  rw [List.dropLast_append_getLast nonempty] at split
  rw [split]
  simp

/-- A covered gap spanning its component, with no internal rays
within any of its lower children. -/
structure SpanningCoveredCeilingWithTurnChildren
    {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
    (order : WordDrawingOrder x height) (injective : Function.Injective height) (g : Gap word) : Prop where
  covered : GapCovered x height g
  spans : x (gapLeft word g) = (gapSegment order injective g).spanLeft ∧
    x (gapRight word g) = (gapSegment order injective g).spanRight
  children : ∃ (m : Nat) (chain : CoveredCeilingChain order injective g m),
    ∀ t (j : Fin word.length), chain.Owns t j.castSucc → chain.Owns t j.succ →
      (word.get j).switchWalls = false

section

variable {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
variable {order : WordDrawingOrder x height} {injective : Function.Injective height}
variable {first : Bool} {g : Gap word} {m : Nat}

/-- A ceiling with exactly one strict lower component has an empty
chain of joining rays, even if some of its span is uncovered. -/
theorem exists_ceiling_chain_of_single_lower_component
    (checked : check (drawWord x height) = true) {q : Gap word}
    (low : (gapSegment order injective q).height < (gapSegment order injective g).height)
    (under : (gapSegment order injective q).Within (gapSegment order injective g))
    (only : ∀ p : Gap word, (gapSegment order injective p).Within (gapSegment order injective g) →
      (gapSegment order injective p).height < (gapSegment order injective g).height →
      (gapSegment order injective p).Within (gapSegment order injective q)) :
    ∃ chain : CoveredCeilingChain order injective g 0,
      (gapSegment order injective q) = (chain.component 0).val.val.ofBelowHeight := by
  classical
  let seg := gapSegment order injective
  let ceiling := seg g
  let root := (seg q).toBelowHeight low
  have rootFull : root.ofBelowHeight = seg q := ofBelowHeight_toBelowHeight _ low
  have rootTop : root.IsTop := by
    intro b reaches
    have below : b.ofBelowHeight.height < ceiling.height := (mem_belowHeight.mp b.runMem).2
    have reachesFull : (seg q).Within b.ofBelowHeight :=
      rootFull ▸ within_ofBelowHeight_iff.mpr reaches
    have inside : b.ofBelowHeight.Within ceiling := by
      rcases reachesFull.containers_chain under with bg | gb
      · exact bg
      · exact (below.not_ge gb.height_le).elim
    obtain ⟨p, atP⟩ := (gapSegment_bijective order injective).2 b.ofBelowHeight
    have back : b.ofBelowHeight.Within (seg q) := atP ▸ only p (atP.symm ▸ inside) (atP.symm ▸ below)
    exact ofBelowHeight_injective ((within_ofBelowHeight_iff.mpr reaches).eq_of_height_eq checked
      (le_antisymm reachesFull.height_le back.height_le))
  let lower : LowerComponent ceiling := ⟨root, rootTop⟩
  have reachesCeiling : root.ofBelowHeight.Within ceiling := rootFull.symm ▸ under
  have meet : MeetsCeiling ceiling lower := by
    obtain ⟨p, path, overlap⟩ := (connects_to_highest_iff_contact checked).mp reachesCeiling
    exact (contact_iff_span_overlap checked lower.val).mp
      ⟨p, lower.property.contains_connected path, overlap⟩
  let contact : CeilingContact ceiling := ⟨lower, meet⟩
  have unique (other : CeilingContact ceiling) : other = contact := by
    obtain ⟨p, pWithin, overlap⟩ := (contact_iff_span_overlap checked other.val.val).mpr other.property
    let b := other.val.val
    have bLow : b.ofBelowHeight.height < ceiling.height := (mem_belowHeight.mp b.runMem).2
    have bWithin : b.ofBelowHeight.Within ceiling :=
      (connects_to_highest_iff_contact checked).mpr
        ⟨p, pWithin.symm.mono (Nat.le_pred_of_lt bLow), overlap⟩
    obtain ⟨r, atR⟩ := (gapSegment_bijective order injective).2 b.ofBelowHeight
    have below : b.ofBelowHeight.Within (seg q) :=
      atR ▸ only r (atR.symm ▸ bWithin) (atR.symm ▸ bLow)
    exact Subtype.ext (Subtype.ext (other.val.property _ (within_ofBelowHeight_iff.mp (rootFull.symm ▸ below))))
  let noRays : IsEmpty {j : Fin word.length // VisibleToGap x height j g} :=
    ⟨fun j => no_visible_ray_of_single_lower_component checked low only j.val j.property⟩
  have one (i j : Fin (0 + 1)) : i = j := Fin.ext (by
    have := i.isLt
    have := j.isLt
    omega)
  let component : Fin (0 + 1) ≃ CeilingContact ceiling :=
    Equiv.ofBijective (fun _ => contact) ⟨fun i j _ => one i j, fun a => ⟨0, (unique a).symm⟩⟩
  let chain : CoveredCeilingChain order injective g 0 :=
    ⟨component, @Equiv.equivOfIsEmpty _ _ inferInstance noRays, fun i j lt => (lt.ne (one i j)).elim,
      fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  exact ⟨chain, rootFull.symm⟩

/-- Exterior cuts on used pages meet the span at either end when
they are incident to lower gaps. -/
private def LowerPortsAtSpanEnds (columns : Finset (Gap word)) (g : Gap word) (left right : Nat) : Prop :=
  ∀ {j : Fin word.length} {p : Gap word}, ¬ RetainedCut columns j → GapIncident p j →
    p ∈ columns → p ≠ g → UsesPage columns (j.val % 2) →
    x (markerPoint j) = left ∨ x (markerPoint j) = right

private theorem child_span_sides (chain : CoveredCeilingChain order injective g m)
    (checked : check (drawWord x height) = true) (t : Fin (m + 1)) :
    (chain.component t).val.val.ofBelowHeight.SpanSidesOpposite := by
  obtain ⟨p, root⟩ := (gapSegment_bijective order injective).2 (chain.component t).val.val.ofBelowHeight
  exact root ▸ spanSidesOpposite_of_check order injective checked p

/-- A boundary cut at the span of a covered ceiling uses an exposed
page of the corresponding end child. Both rays and turns may leave
a lower component. -/
private theorem boundary_port_uses_end_child
    (chain : CoveredCeilingChain order injective g m)
    (checked : check (drawWord x height) = true)
    {j : Fin word.length} {p : Gap word} (incident : GapIncident p j) (mem : p ∈ chain.lowerColumns)
    (boundary : x (markerPoint j) = (gapSegment order injective g).spanLeft ∨
      x (markerPoint j) = (gapSegment order injective g).spanRight) :
    (NeedsStart chain ∧ chain.Owns 0 p ∧ j.val % 2 = (chain.phase + 1) % 2) ∨
    (NeedsFinish chain ∧ chain.Owns (Fin.last m) p ∧ j.val % 2 = (chain.phase + m) % 2) := by
  obtain ⟨t, own⟩ := chain.mem_lowerColumns.mp mem
  by_cases empty : m = 0
  · have only (u : Fin (m + 1)) : t = u := Fin.ext (by have := t.isLt; have := u.isLt; omega)
    by_cases page : j.val % 2 = (chain.phase + 1) % 2
    · exact Or.inl ⟨Or.inl empty, only 0 ▸ own, page⟩
    · exact Or.inr ⟨Or.inl empty, only (Fin.last m) ▸ own, by simp only [empty, Nat.add_zero]; omega⟩
  let parity := child_span_sides chain checked
  let opposite := chain.opposite_contacts_of_child_span_parity parity
  obtain ⟨roofLeft, roofRight⟩ := span_bounds (Within.refl (gapSegment order injective g))
  rcases boundary with atLeft | atRight
  · have atPort : x (gapLeft word p) ≤ x (markerPoint j) := by
      rcases incident_end incident with left | right
      · exact (congrArg x left).le
      · exact (order.gaps p).le.trans_eq (congrArg x right)
    have owner := (chain.owner_at_ceiling_end checked own).1 (atPort.trans (atLeft.trans_le roofLeft))
    have ownFirst : chain.Owns 0 p := owner ▸ own
    have bounds := (span_bounds ownFirst).1
    rw [(spans_ofBelowHeight _).1] at bounds
    have atFirst : x (markerPoint j) = (chain.component 0).val.val.spanLeft := by
      have inside := RayFaceAccounting.CoveredCeilingChain.child_within_ceiling_of_check chain checked 0
      exact le_antisymm (atLeft.trans_le (inside.span_nested.1.trans_eq (spans_ofBelowHeight _).1))
        (bounds.trans atPort)
    have need : NeedsStart chain := Or.inr (atFirst.symm.trans_le (atLeft.trans_le roofLeft))
    let k : Fin m := ⟨0, Nat.pos_of_ne_zero empty⟩
    have contact : (chain.component 0).val.val.spanRight = x (markerPoint (chain.ray k).val) :=
      chain.leftEnd k
    have sides := parity 0 (markerPoint j) (markerPoint (chain.ray k).val)
      (atFirst.trans (spans_ofBelowHeight _).1.symm)
      (contact.symm.trans (spans_ofBelowHeight _).2.symm)
    change (j.val + 1) % 2 ≠ ((chain.ray k).val.val + 1) % 2 at sides
    have page := chain.contact_parity opposite k
    change (chain.ray k).val.val % 2 = (chain.phase + 0) % 2 at page
    exact Or.inl ⟨need, ownFirst, by omega⟩
  · have atPort : x (markerPoint j) ≤ x (gapRight word p) := by
      rcases incident_end incident with left | right
      · exact (congrArg x left).symm.le.trans (order.gaps p).le
      · exact (congrArg x right).symm.le
    have owner := (chain.owner_at_ceiling_end checked own).2 (roofRight.trans_eq atRight.symm |>.trans atPort)
    have ownLast : chain.Owns (Fin.last m) p := owner ▸ own
    have bounds := (span_bounds ownLast).2
    rw [(spans_ofBelowHeight _).2] at bounds
    have atLast : x (markerPoint j) = (chain.component (Fin.last m)).val.val.spanRight := by
      have inside := RayFaceAccounting.CoveredCeilingChain.child_within_ceiling_of_check chain checked (Fin.last m)
      exact le_antisymm (atPort.trans bounds)
        ((spans_ofBelowHeight _).2.symm.trans_le (inside.span_nested.2.trans_eq atRight.symm))
    have need : NeedsFinish chain := Or.inr (roofRight.trans_eq (atRight.symm.trans atLast))
    let k : Fin m := ⟨m - 1, by omega⟩
    have last : k.succ = Fin.last m := Fin.ext (by change m - 1 + 1 = m; omega)
    have contact := chain.rightStart k
    rw [last] at contact
    have sides := parity (Fin.last m) (markerPoint (chain.ray k).val) (markerPoint j)
      (contact.symm.trans (spans_ofBelowHeight _).1.symm)
      (atLast.trans (spans_ofBelowHeight _).2.symm)
    change ((chain.ray k).val.val + 1) % 2 ≠ (j.val + 1) % 2 at sides
    have page := chain.contact_parity opposite k
    change (chain.ray k).val.val % 2 = (chain.phase + (m - 1)) % 2 at page
    exact Or.inr ⟨need, ownLast, by omega⟩


/-- Ports on an attaching turn's page fit in its lower tunnel if
their gaps are that tunnel's gap or overlap it at a lower height. -/
def AttachingTurnFits (lower : Finset (Gap word)) (g : Gap word) (j : Fin word.length) : Prop :=
  ∀ {k p}, ¬ RetainedCut (insert g lower) k → GapIncident p k → p ∈ lower →
    j.val % 2 = k.val % 2 →
    p = portColumn g j ∨ GapOverlap x p (portColumn g j) ∧
      height (gapRun word p) < height (gapRun word (portColumn g j))

/-- A ceiling can attach at a span endpoint, at an enclosing child
tunnel of a child, or on an unused child page when its exterior ports fit. -/
def AttachingPortsCompatible {α : Type} (order : WordDrawingOrder x height)
    (injective : Function.Injective height) (g : Gap word) (lower : Finset (Gap word))
    (childRoot : α → Segment (drawWord x height)) (enclosing : α → Gap word) : Prop :=
  ∀ {j}, IncidentCut lower g j →
    (x (markerPoint j) = (gapSegment order injective g).spanLeft ∨
      x (markerPoint j) = (gapSegment order injective g).spanRight) ∨
    (∃ a, enclosing a = portColumn g j ∧ (gapSegment order injective (portColumn g j)).Within (childRoot a)) ∨
    ∃ a, (gapSegment order injective (portColumn g j)).Within (childRoot a) ∧
      ¬ UsesPage (sublevelColumns (order := order) (injective := injective) (childRoot a)) (j.val % 2) ∧
      AttachingTurnFits (x := x) (height := height) lower g j

private theorem ne_roof_of_lower (chain : CoveredCeilingChain order injective g m)
    (checked : check (drawWord x height) = true) {p : Gap word} (mem : p ∈ chain.lowerColumns) :
    p ≠ g := fun eq => (lt_irrefl _) (eq ▸ ((chain.mem_lowerColumns_iff_within checked).mp mem).1)

private theorem child_ports_at_span_ends_or_enclosure
    (chain : CoveredCeilingChain order injective g m)
    (checked : check (drawWord x height) = true)
    {enclosing : Fin (m + 1) → Gap word}
    (attaching : AttachingPortsCompatible order injective g chain.lowerColumns
      (fun t => (chain.component t).val.val.ofBelowHeight) enclosing)
    (ports : LowerPortsAtSpanEnds (x := x) (insert g chain.lowerColumns) g
      (gapSegment order injective g).spanLeft (gapSegment order injective g).spanRight)
    {t : Fin (m + 1)} {j : Fin word.length} {p : Gap word}
    (own : chain.Owns t p) (incident : GapIncident p j) (leaving : chain.Leaves t j)
    (used : UsesPage (sublevelColumns (order := order) (injective := injective)
      (chain.component t).val.val.ofBelowHeight) (j.val % 2)) :
    (x (markerPoint j) = (chain.component t).val.val.spanLeft ∨
      x (markerPoint j) = (chain.component t).val.val.spanRight) ∨
      enclosing t = p := by
  by_cases atEnclosure : enclosing t = p
  · exact Or.inr atEnclosure
  left
  have ends := marker_at_end_of_incident_gap (x := x) incident
  cases kind : (word.get j).switchWalls
  · have low := chain.mem_lowerColumns.mpr ⟨t, own⟩
    have mem : p ∈ insert g chain.lowerColumns := Finset.mem_insert_of_mem low
    have outer : x (markerPoint j) = (gapSegment order injective g).spanLeft ∨
        x (markerPoint j) = (gapSegment order injective g).spanRight := by
      by_cases kept : RetainedCut (insert g chain.lowerColumns) j
      · have noCut : ¬ (chain.Owns t j.castSucc ∧ chain.Owns t j.succ) := fun h =>
          leaving.elim (fun l => l.2 h.2) (fun r => r.2 h.1)
        obtain ⟨atRoof, atPort⟩ := chain.turn_incident_to_cut_free_child checked own incident kind kept noCut
        rcases attaching atRoof with edge | ⟨u, atQ, owns⟩ | ⟨u, owns, unused, _⟩
        · exact edge
        · have location := chain.owns_unique checked own (atPort ▸ owns)
          exact (atEnclosure (location.symm ▸ atQ.trans atPort)).elim
        · have location := chain.owns_unique checked own (atPort ▸ owns)
          exact (unused (location ▸ used)).elim
      · exact ports kept incident mem (ne_roof_of_lower chain checked low) (used.of_subset (fun _ hp =>
          Finset.mem_insert_of_mem (chain.mem_lowerColumns.mpr ⟨t, mem_sublevelColumns.mp hp⟩)))
    let child := (chain.component t).val.val.ofBelowHeight
    have inside : child.Within (gapSegment order injective g) :=
      RayFaceAccounting.CoveredCeilingChain.child_within_ceiling_of_check chain checked t
    obtain ⟨outerL, outerR⟩ := inside.span_nested
    obtain ⟨innerL, innerR⟩ := span_bounds own
    change child.spanLeft ≤ x (gapLeft word p) at innerL
    change x (gapRight word p) ≤ child.spanRight at innerR
    have width := order.gaps p
    rcases outer with left | right <;> rcases ends with l | r
    · exact Or.inl ((show x (markerPoint j) = child.spanLeft by omega).trans (spans_ofBelowHeight _).1)
    · omega
    · omega
    · exact Or.inr ((show x (markerPoint j) = child.spanRight by omega).trans (spans_ofBelowHeight _).2)
  · have limits := chain.owned_gap_end_at_leaving_ray checked own kind leaving
    exact ends.imp (fun left => left.trans (limits.1 left.symm))
      (fun right => right.trans (limits.2 right.symm))

private theorem uncovered_port_side
    (checked : check (drawWord x height) = true) (uncovered : ¬ GapCovered x height g)
    (A : CeilingContact (gapSegment order injective g)) {j : Fin word.length} {p : Gap word}
    (own : (gapSegment order injective p).Within A.val.val.ofBelowHeight)
    (inc : GapIncident p j)
    (location : (x (markerPoint j) = (gapSegment order injective g).spanLeft ∨
        x (markerPoint j) = (gapSegment order injective g).spanRight) ∨
      GapIncident g j) :
    (A.val.val.spanLeft ≤ x (gapLeft word g) ∧ j.val % 2 ≠ rightEndParity word g) ∨
    (x (gapRight word g) ≤ A.val.val.spanRight ∧ j.val % 2 = rightEndParity word g) := by
  obtain ⟨spanLeft, spanRight⟩ := span_bounds own
  rw [(spans_ofBelowHeight _).1] at spanLeft
  rw [(spans_ofBelowHeight _).2] at spanRight
  change A.val.val.spanLeft ≤ x (gapLeft word p) at spanLeft
  change x (gapRight word p) ≤ A.val.val.spanRight at spanRight
  have ends := marker_at_end_of_incident_gap (x := x) inc
  have wide := order.gaps p
  have pLeft : x (gapLeft word p) ≤ x (markerPoint j) :=
    ends.elim (fun h => h.ge) (fun h => wide.le.trans_eq h.symm)
  have pRight : x (markerPoint j) ≤ x (gapRight word p) :=
    ends.elim (fun h => h.trans_le wide.le) Eq.le
  rcases location with (left | right) | atRoof
  · have phase := (span_end_phase_of_uncovered_and_children checked uncovered (fun B _ => by
        obtain ⟨q, eq⟩ := (gapSegment_bijective order injective).2 B.val.ofBelowHeight
        exact eq ▸ spanSidesOpposite_of_check order injective checked q)).1 _ left
    change (j.val + 1) % 2 = rightEndParity word g at phase
    have roofBound := (span_bounds (Within.refl (gapSegment order injective g))).1
    exact Or.inl ⟨spanLeft.trans (pLeft.trans (left.trans_le roofBound)), by omega⟩
  · have phase := (span_end_phase_of_uncovered_and_children checked uncovered (fun B _ => by
        obtain ⟨q, eq⟩ := (gapSegment_bijective order injective).2 B.val.ofBelowHeight
        exact eq ▸ spanSidesOpposite_of_check order injective checked q)).2 _ right
    change (j.val + 2) % 2 = rightEndParity word g at phase
    have roofBound := (span_bounds (Within.refl (gapSegment order injective g))).2
    exact Or.inr ⟨roofBound.trans (right.symm.trans_le (pRight.trans spanRight)), by omega⟩
  · by_cases atRight : gapRight word g = markerPoint j
    · exact Or.inr ⟨(congrArg x atRight).trans_le (pRight.trans spanRight), ((right_end_iff_parity atRoof).mp atRight).symm⟩
    · have atLeft := (incident_end atRoof).resolve_right atRight
      exact Or.inl ⟨(spanLeft.trans pLeft).trans_eq (congrArg x atLeft).symm,
        fun same => atRight ((right_end_iff_parity atRoof).mpr same.symm)⟩

private theorem lower_child_cannot_span_of_uncovered
    (uncovered : ¬ GapCovered x height g) (A : LowerComponent (gapSegment order injective g)) :
    ¬ (A.val.spanLeft ≤ x (gapLeft word g) ∧ x (gapRight word g) ≤ A.val.spanRight) := by
  obtain ⟨p, lo, hi, noLower⟩ := exists_lower_cut_of_not_covered order uncovered
  rintro ⟨left, right⟩
  obtain ⟨s, _, a, b⟩ := A.val.spans_are_covered (left.trans lo) (hi.trans_le right)
  obtain ⟨q, atQ⟩ := (gapSegment_bijective order injective).2 s.ofBelowHeight
  have level := (mem_belowHeight.mp s.runMem).2
  have low : height (gapRun word q) < height (gapRun word g) := by
    have bound : (gapSegment order injective q).height < (gapSegment order injective g).height := by
      rw [atQ]
      exact level
    simpa only [Segment.height, gapSegment_height] using bound
  exact (noLower q low).elim (fun high => (b.trans_eq (congrArg Segment.right atQ).symm).not_ge high)
    (fun low => low.not_ge ((congrArg Segment.left atQ).trans_le a))

private theorem uncovered_lower_port_uses_exposed_end
    (chain : CeilingContactStrip order injective g m)
    (checked : check (drawWord x height) = true) (uncovered : ¬ GapCovered x height g)
    (parity : ∀ t, (chain.component t).val.val.ofBelowHeight.SpanSidesOpposite)
    {t : Fin (m + 1)} {j : Fin word.length}
    (side :
      ((chain.component t).val.val.spanLeft ≤ x (gapLeft word g) ∧ j.val % 2 ≠ rightEndParity word g) ∨
      (x (gapRight word g) ≤ (chain.component t).val.val.spanRight ∧ j.val % 2 = rightEndParity word g)) :
    (chain.NeedsStart ∧ t = 0 ∧ j.val % 2 = (chain.phase + 1) % 2) ∨
    (chain.NeedsFinish ∧ t = Fin.last m ∧ j.val % 2 = (chain.phase + m) % 2) := by
  by_cases empty : m = 0
  · have only (u : Fin (m + 1)) : t = u := Fin.ext (by have := t.isLt; have := u.isLt; omega)
    by_cases page : j.val % 2 = (chain.phase + 1) % 2
    · exact Or.inl ⟨Or.inl empty, only 0, page⟩
    · exact Or.inr ⟨Or.inl empty, only (Fin.last m), by simp only [empty, Nat.add_zero]; omega⟩
  let opposite := chain.opposite_contacts_of_child_span_parity parity
  rcases side with ⟨left, page⟩ | ⟨right, page⟩
  · have owner : t = 0 := by
      by_contra ne
      have positive : 0 < t.val := Nat.pos_of_ne_zero (fun h => ne (Fin.ext h))
      let k : Fin m := ⟨t.val - 1, by have := t.isLt; omega⟩
      have atT : k.succ = t := Fin.ext (by change t.val - 1 + 1 = t.val; omega)
      exact (chain.ray k).property.2.1.1.not_ge ((chain.rightStart k).symm.trans_le (atT.symm ▸ left))
    subst t
    let k : Fin m := ⟨0, Nat.pos_of_ne_zero empty⟩
    let A := (chain.component 0).val
    have bound : A.val.spanRight ≤ x (gapRight word g) :=
      (not_le.mp (fun h => lower_child_cannot_span_of_uncovered uncovered A ⟨left, h⟩)).le
    have atR : A.val.spanRight = x (markerPoint (chain.ray k).val) := chain.leftEnd k
    have phase := child_side_phase_at_boundary checked A false ⟨left, (chain.ray k).property.2.1.1.trans_eq atR.symm, bound⟩
      (parity 0) _ atR.symm
    have contact := chain.contact_parity opposite k
    change ((chain.ray k).val.val + 2) % 2 = rightEndParity word g at phase
    change (chain.ray k).val.val % 2 = (chain.phase + 0) % 2 at contact
    exact Or.inl ⟨Or.inr left, rfl, by omega⟩
  · have owner : t = Fin.last m := by
      by_contra ne
      let k : Fin m := ⟨t.val, lt_of_le_of_ne (Nat.le_of_lt_succ t.isLt) (fun h => ne (Fin.ext h))⟩
      exact (chain.ray k).property.2.1.2.not_ge (right.trans_eq (chain.leftEnd k))
    subst t
    let k : Fin m := ⟨m - 1, by omega⟩
    let A := (chain.component (Fin.last m)).val
    have bound : x (gapLeft word g) ≤ A.val.spanLeft :=
      (not_le.mp (fun h => lower_child_cannot_span_of_uncovered uncovered A ⟨h, right⟩)).le
    have last : k.succ = Fin.last m := Fin.ext (by change m - 1 + 1 = m; omega)
    have atL : A.val.spanLeft = x (markerPoint (chain.ray k).val) := by
      change (chain.component (Fin.last m)).val.val.spanLeft = _
      rw [← last]
      exact chain.rightStart k
    obtain ⟨s, atR⟩ := span_right_word_point order injective A.val.ofBelowHeight
    have phase := child_side_phase_at_boundary checked A true ⟨bound, atL.trans_lt (chain.ray k).property.2.1.2, right⟩
      (parity (Fin.last m)) s (atR.trans (spans_ofBelowHeight _).2)
    have sides := parity (Fin.last m) (markerPoint (chain.ray k).val) s
      (atL.symm.trans (spans_ofBelowHeight _).1.symm) atR
    have contact := chain.contact_parity opposite k
    change ((chain.ray k).val.val + 1) % 2 ≠ s.val % 2 at sides
    change (chain.ray k).val.val % 2 = (chain.phase + (m - 1)) % 2 at contact
    exact Or.inr ⟨Or.inr right, rfl, by omega⟩

private theorem strict_lower_of_contact (checked : check (drawWord x height) = true)
    {A : CeilingContact (gapSegment order injective g)} {p : Gap word}
    (own : (gapSegment order injective p).Within A.val.val.ofBelowHeight) :
    p ∈ strictLowerColumns order injective g :=
  mem_strictLowerColumns.mpr ⟨own.height_le.trans_lt (mem_belowHeight.mp A.val.val.runMem).2,
    own.trans (contact_within_ceiling checked A)⟩

private theorem incidence_of_lower_port_at_retained_cut
    {j : Fin word.length} {p : Gap word}
    (leaves : ¬ RetainedCut (strictLowerColumns order injective g) j)
    (kept : RetainedCut (insert g (strictLowerColumns order injective g)) j)
    (pm : p ∈ strictLowerColumns order injective g) (inc : GapIncident p j) :
    IncidentCut (strictLowerColumns order injective g) g j ∧ portColumn g j = p := by
  have absent : g ∉ strictLowerColumns order injective g :=
    fun gm => (lt_irrefl _) (mem_strictLowerColumns.mp gm).1
  rcases inc with rfl | rfl
  · have atRoof : j.succ = g := (Finset.mem_insert.mp kept.2).resolve_right (fun mem => leaves ⟨pm, mem⟩)
    have other : j.castSucc ≠ g := fun eq => absent (eq ▸ pm)
    exact ⟨Or.inr ⟨atRoof, pm⟩, ite_eq_right other⟩
  · have atRoof : j.castSucc = g := (Finset.mem_insert.mp kept.1).resolve_right (fun mem => leaves ⟨mem, pm⟩)
    exact ⟨Or.inl ⟨atRoof, pm⟩, ite_eq_left atRoof⟩

private theorem lower_child_of_same_page_ports
    (checked : check (drawWord x height) = true) (uncovered : ¬ GapCovered x height g)
    {A B : CeilingContact (gapSegment order injective g)} {j k : Fin word.length} {p q : Gap word}
    (ownP : (gapSegment order injective p).Within A.val.val.ofBelowHeight)
    (ownQ : (gapSegment order injective q).Within B.val.val.ofBelowHeight)
    (portP : GapIncident p j) (portQ : GapIncident q k)
    (external : x (markerPoint j) = (gapSegment order injective g).spanLeft ∨
      x (markerPoint j) = (gapSegment order injective g).spanRight)
    (atRoof : GapIncident g k) (page : j.val % 2 = k.val % 2) : A = B := by
  have endsP := uncovered_port_side checked uncovered A ownP portP (Or.inl external)
  have endsQ := uncovered_port_side checked uncovered B ownQ portQ (Or.inr atRoof)
  by_contra ne
  have different : A.val ≠ B.val := fun eq => ne (Subtype.ext eq)
  have separated := below_top_spans_separated checked different
  obtain ⟨meetsAleft, meetsAright⟩ := A.property
  obtain ⟨meetsBleft, meetsBright⟩ := B.property
  change A.val.val.spanLeft < x (gapRight word g) at meetsAleft
  change x (gapLeft word g) < A.val.val.spanRight at meetsAright
  change B.val.val.spanLeft < x (gapRight word g) at meetsBleft
  change x (gapLeft word g) < B.val.val.spanRight at meetsBright
  rcases endsP with ⟨leftA, pA⟩ | ⟨rightA, pA⟩ <;>
    rcases endsQ with ⟨leftB, pB⟩ | ⟨rightB, pB⟩ <;> omega

private theorem no_same_page_boundary_attachment
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true)
    {j k : Fin word.length} (external : ¬ RetainedCut (insert g (strictLowerColumns order injective g)) j)
    (turn : IncidentCut (strictLowerColumns order injective g) g k)
    (atJ : x (markerPoint j) = (gapSegment order injective g).spanLeft ∨
      x (markerPoint j) = (gapSegment order injective g).spanRight)
    (atK : x (markerPoint k) = (gapSegment order injective g).spanLeft ∨
      x (markerPoint k) = (gapSegment order injective g).spanRight) : j.val % 2 ≠ k.val % 2 := by
  have low {p} (mem : p ∈ strictLowerColumns order injective g) : height (gapRun word p) < height (gapRun word g) := by
    simpa only [Segment.height, gapSegment_height] using (mem_strictLowerColumns.mp mem).1
  have absent : g ∉ strictLowerColumns order injective g := fun mem => (lt_irrefl _) (low mem)
  have kind := enclosing_turns_of_lower_gaps order absent (fun {_} => low) k turn
  have isTurn : (word.get k).switchWalls = false := by
    split at kind <;> rw [kind] <;> rfl
  have kept : RetainedCut (insert g (strictLowerColumns order injective g)) k := by
    rcases turn with ⟨h, mem⟩ | ⟨h, mem⟩
    · exact ⟨h.symm ▸ Finset.mem_insert_self _ _, Finset.mem_insert_of_mem mem⟩
    · exact ⟨Finset.mem_insert_of_mem mem, h.symm ▸ Finset.mem_insert_self _ _⟩
  have separated : x (markerPoint k) ≠ x (markerPoint j) := fun eq =>
    external ((markerPoint_injective (stations (station_of_turn isTurn) eq)) ▸ kept)
  have phase := spanSidesOpposite_of_check order injective checked g
  intro side
  rcases atJ with jl | jr <;> rcases atK with kl | kr
  · exact separated (kl.trans jl.symm)
  · have h := phase _ _ jl kr
    change (j.val + 1) % 2 ≠ (k.val + 1) % 2 at h
    omega
  · have h := phase _ _ kl jr
    change (k.val + 1) % 2 ≠ (j.val + 1) % 2 at h
    omega
  · exact separated (kr.trans jr.symm)

private theorem same_contact_of_overlapping_gaps
    (checked : check (drawWord x height) = true)
    {A B : CeilingContact (gapSegment order injective g)} {p q : Gap word}
    (ownP : (gapSegment order injective p).Within A.val.val.ofBelowHeight)
    (ownQ : (gapSegment order injective q).Within B.val.val.ofBelowHeight)
    (overlap : GapOverlap x p q) : A = B := by
  by_contra ne
  have split := below_top_spans_separated checked (fun eq => ne (Subtype.ext eq))
  have boundsP := span_bounds ownP
  have boundsQ := span_bounds ownQ
  rw [(spans_ofBelowHeight _).1, (spans_ofBelowHeight _).2] at boundsP boundsQ
  change A.val.val.spanLeft ≤ x (gapLeft word p) ∧ x (gapRight word p) ≤ A.val.val.spanRight at boundsP
  change B.val.val.spanLeft ≤ x (gapLeft word q) ∧ x (gapRight word q) ≤ B.val.val.spanRight at boundsQ
  unfold GapOverlap at overlap
  omega

private theorem ray_at_edge_of_contact_component
    (checked : check (drawWord x height) = true)
    (A : CeilingContact (gapSegment order injective g)) {j : Fin word.length} {p : Gap word}
    (ray : (word.get j).switchWalls = true) (inc : GapIncident p j)
    (own : (gapSegment order injective p).Within A.val.val.ofBelowHeight)
    (leaves : ¬ RetainedCut (sublevelColumns (order := order) (injective := injective) A.val.val.ofBelowHeight) j) :
    x (markerPoint j) = A.val.val.ofBelowHeight.spanLeft ∨ x (markerPoint j) = A.val.val.ofBelowHeight.spanRight := by
  let left := leftTunnelColumn word j
  let right := rightTunnelColumn word j
  have pEq : p = left ∨ p = right := by
    cases dir : goingRight word j.val <;> simpa [GapIncident, left, right, leftTunnelColumn, rightTunnelColumn, dir, or_comm] using inc
  obtain ⟨atLeft, atRight⟩ := adjacent_ray_gaps j ray
  have sameHeight : (gapSegment order injective left).height = (gapSegment order injective right).height := by
    obtain ⟨l, r⟩ := adjacent_ray_runs j ray
    simp only [left, right, Segment.height, gapSegment_height, l, r]
  have notBoth : ¬ ((gapSegment order injective left).Within A.val.val.ofBelowHeight ∧
      (gapSegment order injective right).Within A.val.val.ofBelowHeight) := by
    intro h
    have mem := And.intro (mem_sublevelColumns.mpr h.1) (mem_sublevelColumns.mpr h.2)
    apply leaves
    cases dir : goingRight word j.val <;> simpa [left, right, leftTunnelColumn, rightTunnelColumn, dir, RetainedCut, and_comm] using mem
  have low : A.val.val.ofBelowHeight.height < (gapSegment order injective g).height :=
    (mem_belowHeight.mp A.val.val.runMem).2
  have pLo := (span_bounds own).1
  have pHi := (span_bounds own).2
  rcases pEq with rfl | rfl
  · right
    change x (gapRight word left) ≤ A.val.val.ofBelowHeight.spanRight at pHi
    have before := (congrArg x atLeft).symm.trans_le pHi
    by_contra ne
    have inside := lt_of_le_of_ne before ne
    have childLeft := (spans_ofBelowHeight A.val.val).1.symm.trans_le pLo
    change A.val.val.spanLeft ≤ x (gapLeft word left) at childLeft
    have wide := order.gaps left
    have outside : (gapSegment order injective right).Within A.val.val.ofBelowHeight := by
      apply (A.val.contains_iff_span_overlap checked (sameHeight ▸ own.height_le.trans_lt low)).mpr
      constructor
      · exact childLeft.trans_lt (wide.trans ((congrArg x atLeft).trans_lt
          ((congrArg x atRight).symm.trans_lt (order.gaps right))))
      · exact (congrArg x atRight).trans_lt (inside.trans_eq (spans_ofBelowHeight _).2)
    exact notBoth ⟨own, outside⟩
  · left
    change A.val.val.ofBelowHeight.spanLeft ≤ x (gapLeft word right) at pLo
    have after := pLo.trans_eq (congrArg x atRight)
    by_contra ne
    have inside := lt_of_le_of_ne after (fun eq => ne eq.symm)
    have childRight := pHi.trans_eq (spans_ofBelowHeight A.val.val).2
    change x (gapRight word right) ≤ A.val.val.spanRight at childRight
    have wide := order.gaps right
    have outside : (gapSegment order injective left).Within A.val.val.ofBelowHeight := by
      apply (A.val.contains_iff_span_overlap checked (sameHeight.symm ▸ own.height_le.trans_lt low)).mpr
      constructor
      · exact ((spans_ofBelowHeight _).1.symm.trans_lt inside).trans_eq (congrArg x atLeft).symm
      · exact (order.gaps left).trans ((congrArg x atLeft).trans_lt
          ((congrArg x atRight).symm.trans_lt (wide.trans_le childRight)))
    exact notBoth ⟨outside, own⟩

private theorem separated_child_ports_at_span_or_enclosure
    (checked : check (drawWord x height) = true)
    {enclosing : CeilingContact (gapSegment order injective g) → Gap word}
    (attaching : AttachingPortsCompatible order injective g (strictLowerColumns order injective g)
      (fun A : CeilingContact (gapSegment order injective g) => A.val.val.ofBelowHeight) enclosing)
    (boundary : LowerPortsAtSpanEnds (x := x) (insert g (strictLowerColumns order injective g)) g
      (gapSegment order injective g).spanLeft (gapSegment order injective g).spanRight)
    {A : CeilingContact (gapSegment order injective g)} {j : Fin word.length} {p : Gap word}
    (own : (gapSegment order injective p).Within A.val.val.ofBelowHeight)
    (inc : GapIncident p j)
    (leaves : ¬ RetainedCut (sublevelColumns (order := order) (injective := injective) A.val.val.ofBelowHeight) j)
    (used : UsesPage (sublevelColumns (order := order) (injective := injective) A.val.val.ofBelowHeight) (j.val % 2)) :
    (x (markerPoint j) = A.val.val.ofBelowHeight.spanLeft ∨ x (markerPoint j) = A.val.val.ofBelowHeight.spanRight) ∨
      enclosing A = p := by
  by_cases atEnclosure : enclosing A = p
  · exact Or.inr atEnclosure
  left
  cases kind : (word.get j).switchWalls
  · have pm := strict_lower_of_contact checked own
    have ends : x (markerPoint j) = (gapSegment order injective g).spanLeft ∨
        x (markerPoint j) = (gapSegment order injective g).spanRight := by
      by_cases kept : RetainedCut (insert g (strictLowerColumns order injective g)) j
      · have notLower : ¬ RetainedCut (strictLowerColumns order injective g) j := by
          intro both
          have ov := RayStationStack.incident_gaps_overlap_of_turn order kind
          apply leaves
          rcases inc with rfl | rfl
          · obtain ⟨B, atB⟩ := exists_contact_of_mem_strictLowerColumns checked both.2
            have eq := same_contact_of_overlapping_gaps checked own atB ov
            exact ⟨mem_sublevelColumns.mpr own, mem_sublevelColumns.mpr (eq.symm ▸ atB)⟩
          · obtain ⟨B, atB⟩ := exists_contact_of_mem_strictLowerColumns checked both.1
            have eq := same_contact_of_overlapping_gaps checked own atB ov.symm
            exact ⟨mem_sublevelColumns.mpr (eq.symm ▸ atB), mem_sublevelColumns.mpr own⟩
        obtain ⟨cut, atP⟩ := incidence_of_lower_port_at_retained_cut notLower kept pm inc
        rcases attaching cut with boundary | ⟨B, tag, owns⟩ | ⟨B, owns, unused, _⟩
        · exact boundary
        · have eq := same_contact_of_overlapping_gaps checked own (atP ▸ owns) ⟨order.gaps p, order.gaps p⟩
          exact (atEnclosure (eq.symm ▸ tag.trans atP)).elim
        · have eq := same_contact_of_overlapping_gaps checked own (atP ▸ owns) ⟨order.gaps p, order.gaps p⟩
          exact (unused (eq ▸ used)).elim
      · have ne : p ≠ g := fun eq => (lt_irrefl _) (eq ▸ (mem_strictLowerColumns.mp pm).1)
        exact boundary kept inc (Finset.mem_insert_of_mem pm) ne (used.of_subset (fun _ hp =>
          Finset.mem_insert_of_mem (strict_lower_of_contact checked (A := A) (mem_sublevelColumns.mp hp))))
    obtain ⟨outerL, outerR⟩ := (contact_within_ceiling checked A).span_nested
    obtain ⟨innerL, innerR⟩ := span_bounds own
    change A.val.val.ofBelowHeight.spanLeft ≤ x (gapLeft word p) at innerL
    change x (gapRight word p) ≤ A.val.val.ofBelowHeight.spanRight at innerR
    have wide := order.gaps p
    rcases ends with left | right <;> rcases marker_at_end_of_incident_gap (x := x) inc with l | r
    · exact Or.inl (by omega)
    · omega
    · omega
    · exact Or.inr (by omega)
  · exact ray_at_edge_of_contact_component checked A kind inc own leaves

private theorem uncovered_order_with_separated_strips
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true) (uncovered : ¬ GapCovered x height g)
    (nonempty : Nonempty (CeilingContact (gapSegment order injective g)))
    {enclosing : CeilingContact (gapSegment order injective g) → Gap word}
    (attaching : AttachingPortsCompatible order injective g (strictLowerColumns order injective g)
      (fun A : CeilingContact (gapSegment order injective g) => A.val.val.ofBelowHeight) enclosing)
    (boundary : LowerPortsAtSpanEnds (x := x) (insert g (strictLowerColumns order injective g)) g
      (gapSegment order injective g).spanLeft (gapSegment order injective g).spanRight)
    (children : ∀ A : CeilingContact (gapSegment order injective g),
      ∃ out : SublevelWallOrder order injective first A.val.val.ofBelowHeight,
        out.Encloses (enclosing A)) :
    ∃ out : SublevelWallOrder order injective first (gapSegment order injective g), out.Encloses g := by
  let lower := strictLowerColumns order injective g
  let columns := insert g lower
  have absent : g ∉ lower := fun mem => (lt_irrefl _) (mem_strictLowerColumns.mp mem).1
  have higher {p} (mem : p ∈ lower) : p ≠ g := fun eq => absent (eq ▸ mem)
  have parity (A : CeilingContact (gapSegment order injective g)) : A.val.val.ofBelowHeight.SpanSidesOpposite := by
    obtain ⟨q, eq⟩ := (gapSegment_bijective order injective).2 A.val.val.ofBelowHeight
    exact eq ▸ spanSidesOpposite_of_check order injective checked q
  obtain ⟨n, ⟨strips⟩⟩ := exists_separated_ceiling_strips stations checked nonempty
  choose child encloses using children
  apply SublevelWallOrder.enclose_uncovered_strips stations checked uncovered strips parity child
  · rintro i j p t leaves inc owns ⟨k, side⟩
    have used : UsesPage (strips.chain i).lowerColumns (j.val % 2) :=
      ⟨_, (strips.chain i).retained_contact k, side⟩
    let A := (strips.chain i).component t
    have own : (gapSegment order injective p).Within A.val.val.ofBelowHeight := owns
    have pm := strict_lower_of_contact checked own
    have location : (x (markerPoint j) = (gapSegment order injective g).spanLeft ∨
        x (markerPoint j) = (gapSegment order injective g).spanRight) ∨ GapIncident g j := by
      by_cases kept : RetainedCut columns j
      · obtain ⟨atRoof, _⟩ := incidence_of_lower_port_at_retained_cut leaves kept pm inc
        exact Or.inr ((atRoof.imp And.left And.left).imp Eq.symm Eq.symm)
      · exact Or.inl (boundary kept inc (Finset.mem_insert_of_mem pm) (higher pm)
          (used.of_subset (fun p hp => by
            obtain ⟨u, owns⟩ := (strips.chain i).mem_lowerColumns.mp hp
            exact Finset.mem_insert_of_mem (strict_lower_of_contact checked
              (A := (strips.chain i).component u) owns))))
    exact uncovered_lower_port_uses_exposed_end (strips.chain i) checked uncovered
      (fun k => parity ((strips.chain i).component k)) (uncovered_port_side checked uncovered A own inc location)
  · intro k j p turn outside inc pm side
    have kept : RetainedCut columns k := by
      rcases turn with ⟨eq, other⟩ | ⟨eq, other⟩
      · exact ⟨eq.symm ▸ Finset.mem_insert_self g lower, Finset.mem_insert_of_mem other⟩
      · exact ⟨Finset.mem_insert_of_mem other, eq.symm ▸ Finset.mem_insert_self g lower⟩
    have ex := boundary outside inc (Finset.mem_insert_of_mem pm) (higher pm) ⟨k, kept, side⟩
    rcases attaching turn with atSpan | ⟨A, atPort, own⟩ | ⟨_, _, _, fit⟩
    · exact (no_same_page_boundary_attachment stations checked outside turn ex atSpan side.symm).elim
    · obtain ⟨B, whereP⟩ := exists_contact_of_mem_strictLowerColumns checked pm
      have portAt : GapIncident (portColumn g k) k := by
        unfold portColumn
        split
        · exact Or.inr rfl
        · exact Or.inl rfl
      have aligned : B = A := lower_child_of_same_page_ports checked uncovered whereP own inc portAt ex
        ((turn.imp And.left And.left).imp Eq.symm Eq.symm) side.symm
      rw [aligned] at whereP
      by_cases eq : p = portColumn g k
      · exact Or.inl eq
      · have inside := (encloses A).inside whereP (fun same => eq (same.trans atPort))
        rw [atPort] at inside
        exact Or.inr (Or.inr ⟨A, whereP, own, inside⟩)
    · exact (fit outside inc pm side).imp_right Or.inl

private theorem covered_order_with_compatible_attaching_ports
    (chain : CoveredCeilingChain order injective g m)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true)
    {enclosing : Fin (m + 1) → Gap word}
    (attaching : AttachingPortsCompatible order injective g chain.lowerColumns
      (fun t => (chain.component t).val.val.ofBelowHeight) enclosing)
    (atEnds : LowerPortsAtSpanEnds (x := x) (insert g chain.lowerColumns) g
      (gapSegment order injective g).spanLeft (gapSegment order injective g).spanRight)
    (children : ∀ t, (chain.partition first stations checked
      (chain.opposite_contacts_of_child_span_parity (child_span_sides chain checked))).ChildOrder height t)
    (enclosures : ∀ t {p},
      p ∈ (chain.partition first stations checked
        (chain.opposite_contacts_of_child_span_parity (child_span_sides chain checked))).part t →
      p ≠ enclosing t →
      InsideTunnel (coordinateInterval (children t).order.coord p)
        (coordinateInterval (children t).order.coord (enclosing t))) :
    ∃ layout : PartialWallOrder first word.get (insert g chain.lowerColumns),
      (∀ {p q}, p ∈ insert g chain.lowerColumns → q ∈ insert g chain.lowerColumns →
        GapOverlap x p q → height (gapRun word p) < height (gapRun word q) →
        InsideTunnel (coordinateInterval layout.coord p) (coordinateInterval layout.coord q)) ∧
      (∀ {j p}, ¬ RetainedCut (insert g chain.lowerColumns) j → GapIncident p j →
        p ∈ insert g chain.lowerColumns → ∀ a, layout.Exposed (j.val % 2) (a, p)) ∧
      ∀ p ∈ chain.lowerColumns,
        InsideTunnel (coordinateInterval layout.coord p) (coordinateInterval layout.coord g) := by
  let opposite := chain.opposite_contacts_of_child_span_parity (child_span_sides chain checked)
  let part := chain.partition first stations checked opposite
  let ports : Set (Nat × Wall word.length) := {tag | ∃ j : Fin word.length,
    ¬ RetainedCut (insert g chain.lowerColumns) j ∧ GapIncident tag.2.2 j ∧
      tag.2.2 ∈ insert g chain.lowerColumns ∧ j.val % 2 = tag.1 ∧
      UsesPage (insert g chain.lowerColumns) (j.val % 2)}
  have active {side p} (tag : (side, p) ∈ ports) : p.2 ∈ insert g chain.lowerColumns :=
    tag.choose_spec.2.2.1
  have portEnds {side p} (tag : (side, p) ∈ ports) (mem : p.2 ∈ chain.lowerColumns) :
      (NeedsStart chain ∧ chain.Owns 0 p.2 ∧ side = (chain.phase + 1) % 2 ∧ (children 0).order.Exposed side p) ∨
      (NeedsFinish chain ∧ chain.Owns (Fin.last m) p.2 ∧ side = (chain.phase + m) % 2 ∧
        (children (Fin.last m)).order.Exposed side p) := by
    obtain ⟨j, leaves, incident, col, rfl, used⟩ := tag
    have exposed {t : Fin (m + 1)} (own : chain.Owns t p.2) : (children t).order.Exposed (j.val % 2) p := by
      apply (children t).exposed j _ ((chain.mem_partition_part stations checked opposite).mpr own) incident p.1
      intro kept
      exact leaves ⟨Finset.mem_insert_of_mem (part.mem_part.mp kept.1).1,
        Finset.mem_insert_of_mem (part.mem_part.mp kept.2).1⟩
    rcases boundary_port_uses_end_child chain checked incident mem
      (atEnds leaves incident col (ne_roof_of_lower chain checked mem) used)
      with ⟨need, own, side⟩ | ⟨need, own, side⟩
    · exact Or.inl ⟨need, own, side, exposed own⟩
    · exact Or.inr ⟨need, own, side, exposed own⟩
  have differentPage {side p} (tag : (side, p) ∈ ports) (mem : p.2 ∈ chain.lowerColumns)
      {k : Fin word.length} (attaches : IncidentCut chain.lowerColumns g k)
      (atRoof : x (markerPoint k) = (gapSegment order injective g).spanLeft ∨
        x (markerPoint k) = (gapSegment order injective g).spanRight) : k.val % 2 ≠ side := by
    obtain ⟨j, leaves, incident, col, rfl, used⟩ := tag
    intro same
    have kept : RetainedCut (insert g chain.lowerColumns) k := by
      rcases attaches with ⟨h, m⟩ | ⟨h, m⟩
      · exact ⟨h.symm ▸ Finset.mem_insert_self _ _, Finset.mem_insert_of_mem m⟩
      · exact ⟨Finset.mem_insert_of_mem m, h.symm ▸ Finset.mem_insert_self _ _⟩
    have distinct := fun eq : k = j => leaves (eq ▸ kept)
    have turn : (word.get k).switchWalls = false := by
      apply Bool.eq_false_iff.mpr
      intro ray
      have level := congrArg height (ray_same_run k ray)
      have lower {q : Gap word} (mem : q ∈ chain.lowerColumns) :
          height (gapRun word q) < height (gapRun word g) := by
        simpa only [Segment.height, gapSegment_height] using
          ((chain.mem_lowerColumns_iff_within checked).mp mem).1
      rcases attaches with ⟨h, m⟩ | ⟨h, m⟩
      · exact (lower m).ne (level.symm.trans (congrArg (height ∘ gapRun word) h))
      · exact (lower m).ne (level.trans (congrArg (height ∘ gapRun word) h))
    have separate : x (markerPoint k) ≠ x (markerPoint j) := fun eq =>
      distinct (markerPoint_injective (stations (station_of_turn turn) eq))
    have roof := spanSidesOpposite_of_check order injective checked g
    rcases atRoof with l | r <;>
      rcases atEnds leaves incident col (ne_roof_of_lower chain checked mem) used with start | finish
    · exact separate (l.trans start.symm)
    · have phase := roof _ _ l finish
      change (k.val + 1) % 2 ≠ (j.val + 1) % 2 at phase
      omega
    · have phase := roof _ _ start r
      change (j.val + 1) % 2 ≠ (k.val + 1) % 2 at phase
      omega
    · exact separate (r.trans finish.symm)
  have turnEnds (k) (inc : IncidentCut chain.lowerColumns g k) :=
    turn_ports_at_needed_ends chain stations checked (child_span_sides chain checked) inc
  have compatible {side p} (tag : (side, p) ∈ ports) (mem : p.2 ∈ chain.lowerColumns)
      (k) (inc : IncidentCut chain.lowerColumns g k) (samePage : k.val % 2 = side) :
      ∃ t, chain.Owns t p.2 ∧ chain.Owns t (portColumn g k) ∧
        (children t).order.coord (false, portColumn g k) ≤ (children t).order.coord p ∧
        (children t).order.coord p ≤ (children t).order.coord (true, portColumn g k) := by
    have location {u} (portOwn : chain.Owns u (portColumn g k)) : chain.Owns u p.2 := by
      rcases turnEnds k inc with ⟨needLeft, left, lp⟩ | ⟨needRight, right, rp⟩ <;>
        rcases portEnds tag mem with ⟨atStart, l, pageL, _⟩ | ⟨atFinish, r, pageR, _⟩
      · exact (chain.owns_unique checked left portOwn) ▸ l
      · have even := even_contacts_of_both_ends chain checked needLeft atFinish
        omega
      · have even := even_contacts_of_both_ends chain checked atStart needRight
        omega
      · exact (chain.owns_unique checked right portOwn) ▸ r
    have member {t p} (own : chain.Owns t p) : p ∈ part.part t :=
      (chain.mem_partition_part stations checked opposite).mpr own
    rcases attaching inc with atRoof | ⟨u, atPort, portOwn⟩ | ⟨u, portOwn, _, fit⟩
    · exact (differentPage tag mem inc atRoof samePage).elim
    · have owns := location portOwn
      refine ⟨u, owns, portOwn, wall_inside_closed_tunnel (children u).order (member owns) ?_ p.1⟩
      by_cases eq : p.2 = portColumn g k
      · exact Or.inl eq
      · have contains := enclosures u (member owns) (fun same => eq (same.trans atPort))
        rw [atPort] at contains
        exact Or.inr contains
    · have owns := location portOwn
      refine ⟨u, owns, portOwn, wall_inside_closed_tunnel (children u).order (member owns) ?_ p.1⟩
      obtain ⟨j, leaves, incident, _, rfl, _⟩ := tag
      exact (fit leaves incident mem samePage).imp_right (fun h =>
        (children u).contains (member owns) (member portOwn) h.1 h.2)
  have strip := exists_order_with_needed_ends chain first checked
  obtain ⟨layout, contains, exposed, enclosed⟩ := chain.exists_wall_order_with_outermost_ceiling_of_end_order
    stations checked strip opposite children
    turnEnds ports (fun {_ _} => active) (fun {_ _} => portEnds) (fun {_ _} => compatible)
  refine ⟨layout, contains, ?_, enclosed⟩
  intro j p leaves incident mem a
  by_cases used : UsesPage (insert g chain.lowerColumns) (j.val % 2)
  · exact exposed (j.val % 2) (a, p) ⟨j, leaves, incident, mem, rfl, used⟩
  · exact layout.exposed_of_unused_page used _

/-- A component decomposed by covered ceilings whose attaching turns
meet a span endpoint at each level above the turn-only leaves. -/
inductive CoveredDecompositionWithBoundaryTurns (order : WordDrawingOrder x height) (injective : Function.Injective height) :
    Gap word → Prop where
  | turns {g : Gap word}
      (retained : ∀ j : Fin word.length,
        (gapSegment order injective j.castSucc).Within (gapSegment order injective g) →
        (gapSegment order injective j.succ).Within (gapSegment order injective g) →
        (word.get j).switchWalls = false) :
      CoveredDecompositionWithBoundaryTurns order injective g
  | covered {g : Gap word} {m : Nat} (chain : CoveredCeilingChain order injective g m)
      (cover : GapCovered x height g)
      (attaching : ∀ {j}, IncidentCut chain.lowerColumns g j →
        x (markerPoint j) = (gapSegment order injective g).spanLeft ∨
          x (markerPoint j) = (gapSegment order injective g).spanRight)
      (children : ∀ (t : Fin (m + 1)) (q : Gap word),
        gapSegment order injective q = (chain.component t).val.val.ofBelowHeight →
        CoveredDecompositionWithBoundaryTurns order injective q) :
      CoveredDecompositionWithBoundaryTurns order injective g

/-- A turn-only component can enclose its lower gaps. Exterior cuts at
its root and cuts on a page without retained links are exposed regardless
of their abscissas. -/
theorem SublevelWallOrder.exists_of_internal_turns_enclosing_root
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true)
    (onlyTurns : ∀ j, RetainedCut
      (sublevelColumns (order := order) (injective := injective) (gapSegment order injective g)) j →
      (word.get j).switchWalls = false)
    (ports : ∀ {j p}, ¬ RetainedCut
      (sublevelColumns (order := order) (injective := injective) (gapSegment order injective g)) j →
      GapIncident p j → (gapSegment order injective p).Within (gapSegment order injective g) →
      p ≠ g →
      UsesPage (sublevelColumns (order := order) (injective := injective)
        (gapSegment order injective g)) (j.val % 2) →
      x (markerPoint j) = (gapSegment order injective g).spanLeft ∨
        x (markerPoint j) = (gapSegment order injective g).spanRight) :
    ∃ out : SublevelWallOrder order injective first (gapSegment order injective g), out.RootEnclosed := by
  let root := gapSegment order injective g
  let cols := sublevelColumns (order := order) (injective := injective) root
  let leaves (j : Fin word.length) := ¬ RetainedCut cols j ∧ ¬ GapIncident g j ∧
    UsesPage cols (j.val % 2)
  have member {p : Gap word} : p ∈ cols ↔ (gapSegment order injective p).Within root :=
    mem_sublevelColumns
  have rootMem : g ∈ cols := member.mpr (Within.refl _)
  have none : raysWithin order injective root = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro j present
    obtain ⟨ray, left, right⟩ := mem_raysWithin.mp present
    exact Bool.false_ne_true ((onlyTurns j ⟨member.mpr left, member.mpr right⟩).symm.trans ray)
  obtain ⟨v, uniform⟩ := exists_rightEndParity_of_no_internal_rays order injective checked root none
  have maxHeight : ∀ {p}, some g = some p → ∀ a ∈ cols, a ≠ p →
      height (gapRun word a) < height (gapRun word p) := by
    rintro p same a am ne
    obtain rfl := Option.some.inj same
    have own := member.mp am
    have lt := lt_of_le_of_ne own.height_le (fun eq =>
      ne (gapSegment_injective order injective (own.eq_of_height_eq checked eq)))
    simpa only [root, Segment.height, gapSegment_height] using lt
  obtain ⟨forest, contains, maximal⟩ := exists_turn_forest_of_ports_at_span_ends_with_maximum
    (leaves := leaves) order injective stations checked onlyTurns (fun _ h => h.1)
      (fun _ pm => uniform _ (member.mp pm)) (some g) maxHeight (by
        intro j p active pm inc
        have ends := ports active.1 inc (member.mp pm) (fun eq => active.2.1 (eq ▸ inc)) active.2.2
        have ⟨lo, hi⟩ := span_bounds (member.mp pm)
        change root.spanLeft ≤ x (gapLeft word p) at lo
        change x (gapRight word p) ≤ root.spanRight at hi
        have wide := order.gaps p
        constructor
        · intro atP q qm
          have edge : x (markerPoint j) = root.spanLeft := ends.resolve_right (fun atRight => by
            change x (markerPoint j) = root.spanRight at atRight
            have atX := congrArg x atP
            omega)
          exact edge.trans_le (span_bounds (member.mp qm)).1
        · intro atP q qm
          have edge : x (markerPoint j) = root.spanRight := ends.resolve_left (fun atLeft => by
            change x (markerPoint j) = root.spanLeft at atLeft
            have atX := congrArg x atP
            omega)
          exact (span_bounds (member.mp qm)).2.trans edge.symm.le)
  obtain ⟨walls, nest, free, compare⟩ :=
    contains.exists_wall_order_preserving_forest (first := first) onlyTurns (fun _ h => h.1)
  have enclosure (p) (pm : p ∈ cols) (ne : p ≠ g) :=
    compare (maximal rfl rootMem pm ne)
  refine ⟨⟨walls, fun pm qm ov low => nest (member.mpr pm) (member.mpr qm) ov low, ?_⟩, ?_⟩
  · intro j p outside inc own a
    by_cases eq : p = g
    · subst p
      exact walls.exposed_of_enclosing rootMem enclosure _ _
    have notRoot : ¬ GapIncident g j := by
      intro rootInc
      apply outside
      rcases inc with rfl | rfl <;> rcases rootInc with rfl | rfl
      · exact (eq rfl).elim
      · exact ⟨member.mpr own, rootMem⟩
      · exact ⟨rootMem, member.mpr own⟩
      · exact (eq rfl).elim
    by_cases active : UsesPage cols (j.val % 2)
    · exact free j ⟨outside, notRoot, active⟩ inc (member.mpr own) a
    · exact walls.exposed_of_unused_page active _
  · intro q p rootEq pm ne
    have eq := gapSegment_injective order injective rootEq
    subst q
    exact enclosure p (member.mpr pm) ne

/-- A sole lower sublevel can be enclosed when its ports are exposed
and every port that stays exterior fits in the corresponding attaching
tunnel. The attaching turns may lie inside the span on used pages. -/
structure CeilingOverSingleBase (order : WordDrawingOrder x height)
    (injective : Function.Injective height) (g base enclosing : Gap word) : Prop where
  below : (gapSegment order injective base).height < (gapSegment order injective g).height
  columns : insert g (sublevelColumns (order := order) (injective := injective)
      (gapSegment order injective base)) =
    sublevelColumns (order := order) (injective := injective) (gapSegment order injective g)
  portsFit : ExteriorPortsFit (sublevelColumns (order := order) (injective := injective)
    (gapSegment order injective base)) g (FitsInBase order injective base enclosing)

section

open TunnelWallOrder

variable {b a : Gap word}

/-- At an attaching turn, an exterior port reaching the roof also
reaches the inner tunnel when it starts on the outside of the turn. -/
private theorem exterior_ports_fit_of_rising_to_ceiling
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t) (clear : ConnectorsClear (drawWord x height))
    (lower : (gapSegment order injective b).height < (gapSegment order injective g).height) :
    let cols := sublevelColumns (order := order) (injective := injective) (gapSegment order injective b)
    (∀ {j k p}, (word.get j).switchWalls = false → IncidentCut cols g j → ¬ RetainedCut (insert g cols) k →
      GapIncident p k → p ∈ cols → j.val % 2 = k.val % 2 →
      p = portColumn g j ∨ Rising x height p g ∧
        ((x (gapLeft word p) < x (markerPoint j) ∧ gapLeft word g = markerPoint j) ∨
          (x (markerPoint j) < x (gapRight word p) ∧ gapRight word g = markerPoint j))) →
    ExteriorPortsFit cols g (FitsInBase order injective b a) := by
  dsimp only
  let cols := sublevelColumns (order := order) (injective := injective) (gapSegment order injective b)
  intro ports j k p cut leaves inc pm page
  have low {q : Gap word} (mem : q ∈ cols) : height (gapRun word q) < height (gapRun word g) := by
    simpa only [Segment.height, gapSegment_height] using (mem_sublevelColumns.mp mem).height_le.trans_lt lower
  have absent : g ∉ cols := fun mem => (lt_irrefl _) (low mem)
  have kind := enclosing_turns_of_lower_gaps order absent (fun {_} => low) j cut
  have ends : (word.get j).switchWalls = false ∧
      turnOuter word.get j = g ∧ turnInner word.get j = portColumn g j := by
    by_cases left : j.castSucc = g
    · rw [ite_eq_left left] at kind
      change word[j.val] = .east at kind
      simp [kind, Junction.switchWalls, turnOuter, turnInner, portColumn, left]
    · rw [ite_eq_right left] at kind
      change word[j.val] = .west at kind
      have right : j.succ = g := (cut.resolve_left fun atRoof => left atRoof.1).1
      simp [kind, Junction.switchWalls, turnOuter, turnInner, portColumn, left, right]
  rcases ports ends.1 cut leaves inc pm page with same | ⟨rises, outside⟩
  · exact Or.inl same
  have path := rising_to_inner_of_outside order injective (fun {_ _} => stations) clear ends.1
    (ends.2.1.symm ▸ rises) (ends.2.1.symm ▸ outside)
  exact Or.inr ⟨mem_sublevelColumns.mp pm, Or.inl (ends.2.2 ▸ path)⟩

/-- At the visible end of the first gap, a rising path can stay on
one side of the station as long as no gap of the path crosses it. -/
private theorem rising_stays_at_visible_end {p q : Gap word} {line : Nat}
    (path : Rising x height p q)
    (clear : ∀ {r}, Rising x height p r → Relation.ReflTransGen (RisingOverlap x height) r q →
      ¬ (x (gapLeft word r) < line ∧ line < x (gapRight word r))) :
    (line ≤ x (gapLeft word p) → line ≤ x (gapLeft word q)) ∧
      (x (gapRight word p) ≤ line → x (gapRight word q) ≤ line) := by
  have advance {i r : Gap word} (overlap : GapOverlap x i r)
      (noCross : ¬ (x (gapLeft word r) < line ∧ line < x (gapRight word r))) :
      (line ≤ x (gapLeft word i) → line ≤ x (gapLeft word r)) ∧
        (x (gapRight word i) ≤ line → x (gapRight word r) ≤ line) := by
    constructor
    · exact fun before => le_of_not_gt fun after => noCross ⟨after, before.trans_lt overlap.1⟩
    · exact fun before => le_of_not_gt fun after => noCross ⟨overlap.2.trans_le before, after⟩
  induction path with
  | single edge => exact advance edge.1 (clear (.single edge) .refl)
  | tail earlier edge ih =>
    have step := advance edge.1 (clear (.tail earlier edge) .refl)
    have prev := ih (fun {_} walk suffix => clear walk (.tail suffix edge))
    exact ⟨fun before => step.1 (prev.1 before), fun before => step.2 (prev.2 before)⟩

private theorem outside_of_visible_rising_port
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    {j k : Fin word.length} {p : Gap word} (atG : GapIncident g j) (atP : GapIncident p k)
    (jTurn : (word.get j).switchWalls = false)
    (aligned : rightEndParity word p = rightEndParity word g)
    (different : j ≠ k) (page : j.val % 2 = k.val % 2) (path : Rising x height p g)
    (visible : ∀ q : Gap word, (gapSegment order injective q).Within (gapSegment order injective g) →
      x (gapLeft word q) ≤ x (markerPoint k) → x (markerPoint k) ≤ x (gapRight word q) →
      height (gapRun word q) ≤ height (gapRun word p)) :
    (x (gapLeft word p) < x (markerPoint j) ∧ gapLeft word g = markerPoint j) ∨
      (x (markerPoint j) < x (gapRight word p) ∧ gapRight word g = markerPoint j) := by
  let seg := gapSegment order injective
  have atRight : gapRight word g = markerPoint j ↔ gapRight word p = markerPoint k := by
    rw [right_end_iff_parity atG, right_end_iff_parity atP, aligned, page]
  have noCross {q : Gap word} (rises : Rising x height p q)
      (suffix : Relation.ReflTransGen (RisingOverlap x height) q g) :
      ¬ (x (gapLeft word q) < x (markerPoint k) ∧ x (markerPoint k) < x (gapRight word q)) := by
    rintro ⟨left, right⟩
    have own : (seg q).Within (seg g) := by
      rcases Relation.reflTransGen_iff_eq_or_transGen.mp suffix with eq | rest
      · exact eq ▸ Within.refl _
      · exact Rising.within order injective rest
    exact rises.height_lt.not_ge (visible q own left.le right.le)
  have stays := rising_stays_at_visible_end path (fun {_} => noCross)
  have distinct : x (markerPoint j) ≠ x (markerPoint k) :=
    fun eq => different (markerPoint_injective (stations (station_of_turn jTurn) eq))
  rcases incident_end atG with gLeft | gRight
  · have pLeft : gapLeft word p = markerPoint k := (incident_end atP).resolve_right fun pRight => by
      have same := gLeft.trans (atRight.mpr pRight).symm
      exact (order.gaps g).ne (congrArg x same)
    have le := stays.1 (congrArg x pLeft).ge
    rw [gLeft] at le
    refine Or.inl ⟨?_, gLeft⟩
    rw [pLeft]
    exact lt_of_le_of_ne le (Ne.symm distinct)
  · have pRight := atRight.mp gRight
    have le := stays.2 (congrArg x pRight).le
    rw [gRight] at le
    refine Or.inr ⟨?_, gRight⟩
    rw [pRight]
    exact lt_of_le_of_ne le distinct

/-- All turns that leave a sublevel have the indicated right-end
parity on their retained gap. -/
def ExteriorTurnsHavePhase (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (g : Gap word) (phase : Nat) : Prop :=
  ∀ {k p}, ¬ RetainedCut (sublevelColumns (order := order) (injective := injective)
      (gapSegment order injective g)) k → GapIncident p k →
    (gapSegment order injective p).Within (gapSegment order injective g) →
    (word.get k).switchWalls = false → rightEndParity word p = phase

private theorem visible_exterior_turn
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true)
    {k : Fin word.length} {p : Gap word}
    (outside : ¬ RetainedCut (sublevelColumns (order := order) (injective := injective)
      (gapSegment order injective g)) k) (inc : GapIncident p k)
    (own : (gapSegment order injective p).Within (gapSegment order injective g))
    (turn : (word.get k).switchWalls = false) :
    ∀ q : Gap word, (gapSegment order injective q).Within (gapSegment order injective g) →
      x (gapLeft word q) ≤ x (markerPoint k) → x (markerPoint k) ≤ x (gapRight word q) →
      height (gapRun word q) ≤ height (gapRun word p) := by
  let seg := gapSegment order injective
  have above {r : Gap word} (rm : ¬ (seg r).Within (seg g)) (overlap : GapOverlap x r p) :
      (seg g).height < height (gapRun word r) := by
    by_contra! le
    have connected : ConnectedBelow (seg g).height (seg r) (seg p) :=
      ConnectedBelow.of_overlap (by simpa only [seg, Segment.height, gapSegment_height] using le)
        own.height_le overlap
    exact rm (connected.trans own)
  have geom := RayStationStack.incident_gaps_overlap_of_turn order turn
  rcases inc with rfl | rfl
  · have low := above (r := k.succ) (fun ownR => outside
        ⟨mem_sublevelColumns.mpr own, mem_sublevelColumns.mpr ownR⟩) geom.symm
    exact visible_lower_port_of_turn (fun {_ _} => stations) checked turn (Or.inl ⟨rfl, rfl⟩) low
  · have low := above (r := k.castSucc) (fun ownR => outside
        ⟨mem_sublevelColumns.mpr ownR, mem_sublevelColumns.mpr own⟩) geom
    exact visible_lower_port_of_turn (fun {_ _} => stations) checked turn (Or.inr ⟨rfl, rfl⟩) low

theorem ExteriorTurnsHavePhase.of_visible_phase
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true)
    (phase : (gapSegment order injective g).VisibleGapsHaveSpanPhase order injective) :
    ExteriorTurnsHavePhase order injective g (rightEndParity word g) := by
  intro k p outside atP own turn
  let seg := gapSegment order injective
  have visible := visible_exterior_turn (fun {_ _} => stations) checked outside atP own turn
  obtain ⟨s, atSpan⟩ := span_right_word_point order injective (seg g)
  have top (q : Gap word) (own : (seg q).Within (seg g)) : height (gapRun word q) ≤ height (gapRun word g) := by
    simpa only [seg, Segment.height, gapSegment_height] using own.height_le
  have gPhase := phase g (Within.refl _) _ le_rfl (order.gaps g).le
    (fun q own _ _ => top q own) s atSpan
  have bounds : x (gapLeft word p) ≤ x (markerPoint k) ∧ x (markerPoint k) ≤ x (gapRight word p) := by
    rcases incident_end atP with l | r
    · rw [← l]
      exact ⟨le_rfl, (order.gaps p).le⟩
    · rw [← r]
      exact ⟨(order.gaps p).le, le_rfl⟩
  have pPhase := phase p own _ bounds.1 bounds.2 visible s atSpan
  exact pPhase.symm.trans gPhase

/-- Exterior turns reaching the ceiling by rising overlaps fit the
attaching tunnel when their folded sides agree with the ceiling. -/
theorem CeilingOverSingleBase.of_rising_turns
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t) (checked : check (drawWord x height) = true)
    (below : (gapSegment order injective b).height < (gapSegment order injective g).height)
    (columns : insert g (sublevelColumns (order := order) (injective := injective) (gapSegment order injective b)) =
      sublevelColumns (order := order) (injective := injective) (gapSegment order injective g))
    (phase : ExteriorTurnsHavePhase order injective g (rightEndParity word g))
    (exterior : ∀ {k p}, ¬ RetainedCut (sublevelColumns (order := order) (injective := injective)
        (gapSegment order injective g)) k → GapIncident p k →
      (gapSegment order injective p).Within (gapSegment order injective b) →
      (word.get k).switchWalls = false ∧ Rising x height p g) :
    CeilingOverSingleBase order injective g b a := by
  refine ⟨below, columns, ?_⟩
  have clear := (simpleCenterline_drawWord_iff_of_order order injective (fun {_ _} => stations)).mp
    (geometryValid_of_check checked).1
  apply exterior_ports_fit_of_rising_to_ceiling (fun {_ _} => stations) clear below
  intro j k p jTurn cut leaves inc pm side
  have outside : ¬ RetainedCut (sublevelColumns (order := order) (injective := injective)
      (gapSegment order injective g)) k := columns ▸ leaves
  obtain ⟨turn, path⟩ := exterior outside inc (mem_sublevelColumns.mp pm)
  let seg := gapSegment order injective
  have own : (seg p).Within (seg g) := mem_sublevelColumns.mp (columns ▸ Finset.mem_insert_of_mem pm)
  have kept : RetainedCut (insert g (sublevelColumns (order := order) (injective := injective) (seg b))) j := by
    rcases cut with ⟨eq, mem⟩ | ⟨eq, mem⟩
    · exact ⟨eq.symm ▸ Finset.mem_insert_self _ _, Finset.mem_insert_of_mem mem⟩
    · exact ⟨Finset.mem_insert_of_mem mem, eq.symm ▸ Finset.mem_insert_self _ _⟩
  have distinct : j ≠ k := fun eq => leaves (eq ▸ kept)
  have atG : GapIncident g j := (cut.imp And.left And.left).imp Eq.symm Eq.symm
  exact Or.inr ⟨path, outside_of_visible_rising_port (fun {_ _} => stations)
    atG inc jTurn (phase outside inc own turn) distinct side path
    (visible_exterior_turn (fun {_ _} => stations) checked outside inc own turn)⟩

/-- A sole lower component accepts an enclosing ceiling if each
remaining exterior port is a turn that reaches the ceiling by rising
overlaps. The visible phase aligns each such port with the new turn
on its page. -/
theorem CeilingOverSingleBase.of_visible_rising_turns
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t) (checked : check (drawWord x height) = true)
    (below : (gapSegment order injective b).height < (gapSegment order injective g).height)
    (columns : insert g (sublevelColumns (order := order) (injective := injective) (gapSegment order injective b)) =
      sublevelColumns (order := order) (injective := injective) (gapSegment order injective g))
    (phase : (gapSegment order injective g).VisibleGapsHaveSpanPhase order injective)
    (exterior : ∀ {k p}, ¬ RetainedCut (sublevelColumns (order := order) (injective := injective)
        (gapSegment order injective g)) k → GapIncident p k →
      (gapSegment order injective p).Within (gapSegment order injective b) →
      (word.get k).switchWalls = false ∧ Rising x height p g) :
    CeilingOverSingleBase order injective g b a :=
  .of_rising_turns (fun {_ _} => stations) checked below columns
    (ExteriorTurnsHavePhase.of_visible_phase (fun {_ _} => stations) checked phase) (fun {_ _} => exterior)

end

/-- A sequence of single-ceiling insertions preserves the exposure
supplied by each insertion for the next one. -/
inductive CeilingsOverSingleBase (order : WordDrawingOrder x height)
    (injective : Function.Injective height) : Gap word → Gap word → Gap word → Prop where
  | single {g b a : Gap word} (shape : CeilingOverSingleBase order injective g b a) :
      CeilingsOverSingleBase order injective g b a
  | extend {g c b a : Gap word} (shape : CeilingOverSingleBase order injective g c c)
      (lower : CeilingsOverSingleBase order injective c b a) :
      CeilingsOverSingleBase order injective g b a

theorem CeilingsOverSingleBase.base_below {b a : Gap word}
    (shape : CeilingsOverSingleBase order injective g b a) :
    (gapSegment order injective b).height < (gapSegment order injective g).height := by
  induction shape with
  | single shape => exact shape.below
  | extend shape _ low => exact low.trans shape.below

theorem CeilingsOverSingleBase.assemble {b a : Gap word}
    (shape : CeilingsOverSingleBase order injective g b a)
    (base : SublevelWallOrder order injective first (gapSegment order injective b))
    (anchor : base.Encloses a) :
    ∃ out : SublevelWallOrder order injective first (gapSegment order injective g), out.Encloses g := by
  induction shape with
  | single shape => exact base.enclose_single_child anchor shape.below shape.columns shape.portsFit
  | extend shape _ ih =>
    obtain ⟨child, encloses⟩ := ih base anchor
    exact child.enclose_single_child encloses shape.below shape.columns shape.portsFit

/-- A geometric sublevel is indexed by its highest gap and by the
gap that encloses its wall order. In the disjoint-ceiling case those
indices can differ. -/
inductive CeilingDecomposition (order : WordDrawingOrder x height) (injective : Function.Injective height) :
    Gap word → Gap word → Prop where
  | turns {g : Gap word}
      (retained : ∀ j : Fin word.length,
        (gapSegment order injective j.castSucc).Within (gapSegment order injective g) →
        (gapSegment order injective j.succ).Within (gapSegment order injective g) →
        (word.get j).switchWalls = false) :
      CeilingDecomposition order injective g g
  | cutFree {g : Gap word}
      (noCut : ∀ j : Fin word.length, (gapSegment order injective j.castSucc).Within (gapSegment order injective g) →
        (gapSegment order injective j.succ).Within (gapSegment order injective g) → False) :
      CeilingDecomposition order injective g g
  | ceiling {g : Gap word} {m : Nat} (chain : CoveredCeilingChain order injective g m)
      (enclosing : Fin (m + 1) → Gap word)
      (attaching : AttachingPortsCompatible order injective g chain.lowerColumns
        (fun t => (chain.component t).val.val.ofBelowHeight) enclosing)
      (children : ∀ (t : Fin (m + 1)) (q : Gap word),
        gapSegment order injective q = (chain.component t).val.val.ofBelowHeight →
        CeilingDecomposition order injective q (enclosing t)) :
      CeilingDecomposition order injective g g
  | separated {g : Gap word}
      (uncovered : ¬ GapCovered x height g)
      (nonempty : Nonempty (CeilingContact (gapSegment order injective g)))
      (enclosing : CeilingContact (gapSegment order injective g) → Gap word)
      (attaching : AttachingPortsCompatible order injective g (strictLowerColumns order injective g)
        (fun A : CeilingContact (gapSegment order injective g) => A.val.val.ofBelowHeight) enclosing)
      (children : ∀ (A : CeilingContact (gapSegment order injective g)) (q : Gap word),
        gapSegment order injective q = A.val.val.ofBelowHeight →
        CeilingDecomposition order injective q (enclosing A)) :
      CeilingDecomposition order injective g g
  | singleBase {g base enclosing : Gap word}
      (shape : CeilingsOverSingleBase order injective g base enclosing)
      (basePorts : ∀ {j p}, ¬ RetainedCut (sublevelColumns (order := order) (injective := injective)
          (gapSegment order injective base)) j →
        GapIncident p j → (gapSegment order injective p).Within (gapSegment order injective base) →
        UsesPage (sublevelColumns (order := order) (injective := injective)
          (gapSegment order injective base)) (j.val % 2) →
        (x (markerPoint j) = (gapSegment order injective base).spanLeft ∨
          x (markerPoint j) = (gapSegment order injective base).spanRight) ∨ enclosing = p)
      (lower : CeilingDecomposition order injective base enclosing) :
      CeilingDecomposition order injective g g
  | pair {g c base enclosing : Gap word}
      (shape : CeilingsWithCommonBase order injective g c base enclosing)
      (lower : CeilingDecomposition order injective base enclosing) :
      CeilingDecomposition order injective g c

/-- Attach a ceiling to its sole child at a span endpoint or at
the child's enclosing tunnel. -/
theorem CeilingDecomposition.of_single_lower_component
    (checked : check (drawWord x height) = true) {q enclosing : Gap word}
    (low : (gapSegment order injective q).height < (gapSegment order injective g).height)
    (under : (gapSegment order injective q).Within (gapSegment order injective g))
    (only : ∀ p : Gap word, (gapSegment order injective p).Within (gapSegment order injective g) →
      (gapSegment order injective p).height < (gapSegment order injective g).height →
      (gapSegment order injective p).Within (gapSegment order injective q))
    (attaching : ∀ {j}, GapIncident g j →
      (gapSegment order injective (portColumn g j)).Within (gapSegment order injective q) →
      (x (markerPoint j) = (gapSegment order injective g).spanLeft ∨
        x (markerPoint j) = (gapSegment order injective g).spanRight) ∨
      enclosing = portColumn g j)
    (child : CeilingDecomposition order injective q enclosing) :
    CeilingDecomposition order injective g g := by
  obtain ⟨chain, childRoot⟩ := exists_ceiling_chain_of_single_lower_component checked low under only
  refine .ceiling chain (fun _ => enclosing) ?_ ?_
  · intro j incident
    have below := (chain.mem_lowerColumns_iff_within checked).mp (port_mem incident)
    have atRoof : GapIncident g j := (incident.imp And.left And.left).imp Eq.symm Eq.symm
    have own := only _ below.2 below.1
    rcases attaching atRoof own with boundary | atPort
    · exact Or.inl boundary
    · refine Or.inr (Or.inl ⟨0, atPort, ?_⟩)
      change (gapSegment order injective (portColumn g j)).Within (chain.component 0).val.val.ofBelowHeight
      rw [← childRoot]
      exact own
  · intro t p root
    have zero : t = 0 := Fin.ext (by have := t.isLt; omega)
    subst t
    have equal := gapSegment_injective order injective (root.trans childRoot.symm)
    subst p
    exact child

/-- Recursively assemble one chain of touching lower components using
only the exposed pages at the ends the ceiling reaches. -/
theorem CeilingDecomposition.of_touching_lower_contacts
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true)
    (nonempty : Nonempty (CeilingContact (gapSegment order injective g)))
    (touch : ∀ (A B : CeilingContact (gapSegment order injective g)),
      A.val.val.spanLeft < B.val.val.spanLeft →
      (∀ C : CeilingContact (gapSegment order injective g),
        ¬ (A.val.val.spanLeft < C.val.val.spanLeft ∧ C.val.val.spanLeft < B.val.val.spanLeft)) →
      A.val.val.spanRight = B.val.val.spanLeft)
    (enclosing : CeilingContact (gapSegment order injective g) → Gap word)
    (attaching : AttachingPortsCompatible order injective g (strictLowerColumns order injective g)
      (fun A : CeilingContact (gapSegment order injective g) => A.val.val.ofBelowHeight) enclosing)
    (children : ∀ (A : CeilingContact (gapSegment order injective g)) (q : Gap word),
      gapSegment order injective q = A.val.val.ofBelowHeight →
      CeilingDecomposition order injective q (enclosing A)) :
    CeilingDecomposition order injective g g := by
  obtain ⟨m, ⟨chain⟩⟩ := exists_ceiling_chain_of_consecutive_contacts_touch order injective
    stations checked nonempty touch
  have same : chain.lowerColumns = strictLowerColumns order injective g :=
    Finset.ext fun _ => (chain.mem_lowerColumns_iff_within checked).trans mem_strictLowerColumns.symm
  refine .ceiling chain (fun t => enclosing (chain.component t)) ?_
    (fun t q root => children (chain.component t) q root)
  intro j incident
  rcases attaching (same ▸ incident) with boundary | ⟨A, atPort, own⟩ | ⟨A, own, unused, fit⟩
  · exact Or.inl boundary
  · obtain ⟨t, rfl⟩ := chain.component.surjective A
    exact Or.inr (Or.inl ⟨t, atPort, own⟩)
  · obtain ⟨t, rfl⟩ := chain.component.surjective A
    exact Or.inr (Or.inr ⟨t, own, unused, same.symm ▸ fit⟩)

private theorem sublevelColumns_eq_insert_chain (chain : CoveredCeilingChain order injective g m)
    (checked : check (drawWord x height) = true) :
    insert g chain.lowerColumns =
      sublevelColumns (order := order) (injective := injective) (gapSegment order injective g) := by
  rw [← sublevelColumns_eq_insert_strictLowerColumns checked]
  congr 1
  exact Finset.ext fun _ => (chain.mem_lowerColumns_iff_within checked).trans mem_strictLowerColumns.symm

theorem CeilingDecomposition.sublevelOrder
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true) (g : Gap word) :
    ∀ {enclosing : Gap word}, CeilingDecomposition order injective g enclosing →
      (∀ {j p}, ¬ RetainedCut (sublevelColumns (order := order) (injective := injective)
          (gapSegment order injective g)) j →
        GapIncident p j → (gapSegment order injective p).Within (gapSegment order injective g) →
        UsesPage (sublevelColumns (order := order) (injective := injective)
          (gapSegment order injective g)) (j.val % 2) →
        (x (markerPoint j) = (gapSegment order injective g).spanLeft ∨
          x (markerPoint j) = (gapSegment order injective g).spanRight) ∨ enclosing = p) →
      ∃ out : SublevelWallOrder order injective first (gapSegment order injective g),
        out.Encloses enclosing := by
  induction g using (measure fun g : Gap word => (gapSegment order injective g).height).wf.induction with
  | h g ih =>
    intro enclosing shape ports
    cases shape with
    | turns onlyTurns =>
      obtain ⟨out, inside⟩ :=
        SublevelWallOrder.exists_of_internal_turns_enclosing_root (first := first) stations checked
          (fun j kept => onlyTurns j (mem_sublevelColumns.mp kept.1) (mem_sublevelColumns.mp kept.2))
          (fun outside inc own ne used => (ports outside inc own used).resolve_right (fun eq => ne eq.symm))
      exact ⟨out, inside.encloses⟩
    | cutFree noCut =>
      obtain ⟨out, inside⟩ := SublevelWallOrder.exists_of_no_retained_cuts (first := first) checked
        (fun j kept => noCut j (mem_sublevelColumns.mp kept.1) (mem_sublevelColumns.mp kept.2))
      exact ⟨out, inside.encloses⟩
    | ceiling chain enclosing attaching lower =>
      let opposite := chain.opposite_contacts_of_child_span_parity (child_span_sides chain checked)
      let partition := chain.partition first stations checked opposite
      have same := sublevelColumns_eq_insert_chain chain checked
      have boundary : LowerPortsAtSpanEnds (x := x) (insert g chain.lowerColumns) g
          (gapSegment order injective g).spanLeft (gapSegment order injective g).spanRight := by
        intro j p leaves inc mem ne used
        exact (ports (same ▸ leaves) inc (mem_sublevelColumns.mp (same ▸ mem)) (same ▸ used)).resolve_right
          (fun eq => ne eq.symm)
      have children (t) : ∃ out : partition.ChildOrder height t,
          ∀ {p}, p ∈ partition.part t → p ≠ enclosing t →
            InsideTunnel (coordinateInterval out.order.coord p) (coordinateInterval out.order.coord (enclosing t)) := by
        obtain ⟨q, atQ⟩ := (gapSegment_bijective order injective).2 (chain.component t).val.val.ofBelowHeight
        have low : (gapSegment order injective q).height < (gapSegment order injective g).height := by
          rw [atQ]
          exact (mem_belowHeight.mp (chain.component t).val.val.runMem).2
        obtain ⟨out, enclosesRoot⟩ := ih q low (lower t q atQ) (by
          intro j p leaves inc own used
          have own' : chain.Owns t p := by
            change (gapSegment order injective p).Within (chain.component t).val.val.ofBelowHeight
            rw [← atQ]
            exact own
          have leaves' := chain.leaves_of_incident_no_cut own' inc
            (fun both => leaves ⟨mem_sublevelColumns.mpr (atQ.symm ▸ both.1),
              mem_sublevelColumns.mpr (atQ.symm ▸ both.2)⟩)
          rcases child_ports_at_span_ends_or_enclosure chain checked attaching boundary own' inc leaves' (atQ ▸ used) with edge | eq
          · exact Or.inl (by simpa only [atQ, spans_ofBelowHeight] using edge)
          · exact Or.inr eq)
        obtain ⟨child, coords⟩ := out.toChildOrder partition t (fun p =>
          (chain.mem_partition_part stations checked opposite).trans (atQ ▸ Iff.rfl))
        refine ⟨child, ?_⟩
        intro p mem distinct
        rw [coords]
        exact enclosesRoot.inside (atQ.symm ▸ (chain.mem_partition_part stations checked opposite).mp mem) distinct
      choose child childRoot using children
      obtain ⟨layout, inside, exposed, enclosed⟩ :=
        covered_order_with_compatible_attaching_ports chain stations checked attaching boundary child childRoot
      obtain ⟨out, coords⟩ := SublevelWallOrder.of_columns_eq same layout inside exposed
      refine ⟨out, ⟨Within.refl _, ?_⟩⟩
      intro p own ne
      rw [coords]
      exact enclosed p ((Finset.mem_insert.mp (same.symm ▸ mem_sublevelColumns.mpr own)).resolve_left ne)
    | separated uncovered nonempty enclosing attaching lower =>
      have same := sublevelColumns_eq_insert_strictLowerColumns (order := order) (injective := injective) (g := g) checked
      have boundary : LowerPortsAtSpanEnds (x := x) (insert g (strictLowerColumns order injective g)) g
          (gapSegment order injective g).spanLeft (gapSegment order injective g).spanRight := by
        intro j p leaves inc mem ne used
        exact (ports (same ▸ leaves) inc (mem_sublevelColumns.mp (same ▸ mem)) (same ▸ used)).resolve_right
          (fun eq => ne eq.symm)
      have children (A : CeilingContact (gapSegment order injective g)) :
          ∃ out : SublevelWallOrder order injective first A.val.val.ofBelowHeight,
            out.Encloses (enclosing A) := by
        obtain ⟨q, atQ⟩ := (gapSegment_bijective order injective).2 A.val.val.ofBelowHeight
        have low : (gapSegment order injective q).height < (gapSegment order injective g).height := by
          rw [atQ]
          exact (mem_belowHeight.mp A.val.val.runMem).2
        rw [← atQ]
        apply ih q low (lower A q atQ)
        intro j p leaves inc own used
        rcases separated_child_ports_at_span_or_enclosure checked attaching boundary (atQ ▸ own) inc (atQ ▸ leaves) (atQ ▸ used)
          with edge | eq
        · exact Or.inl (by simpa only [atQ] using edge)
        · exact Or.inr eq
      exact uncovered_order_with_separated_strips stations checked uncovered nonempty attaching boundary children
    | @singleBase _ base anchor shape basePorts child =>
      obtain ⟨out, enclosing⟩ := ih base shape.base_below child (fun {_ _} => basePorts)
      exact shape.assemble out enclosing
    | @pair _ _ base anchor shape child =>
      have low : (gapSegment order injective base).height < (gapSegment order injective g).height := by
        have low := (shape.lowerBase base (Within.refl _)).trans shape.lowerCeiling
        simpa only [Segment.height, gapSegment_height] using low
      obtain ⟨out, enclosing⟩ := ih base low child (fun {_ _} => shape.basePorts)
      exact shape.assemble out enclosing

private theorem Blocks.columns_eq_sublevel
    {blocks : Blocks first x} {i : Fin (blocks.boundaries + 1)}
    (checked : check (drawWord x height) = true)
    (top : ∀ a b : Gap word, blocks.index a = blocks.index b ↔
      topComponent checked (gapSegment order injective a) = topComponent checked (gapSegment order injective b))
    (gm : g ∈ blocks.columns i)
    (highest : ∀ {p}, p ∈ blocks.columns i → p ≠ g → height (gapRun word p) < height (gapRun word g)) :
    sublevelColumns (order := order) (injective := injective) (gapSegment order injective g) = blocks.columns i := by
  have root := blocks.highest_gap_eq_top_root checked top gm highest
  ext p
  rw [mem_sublevelColumns]
  constructor
  · intro own
    have eq := (top p g).mpr (topComponent_eq_of_within checked (root ▸ own))
    exact blocks.mem_columns.mpr ((blocks.mem_columns.mp gm).trans eq.symm)
  · intro pm
    have same := (top p g).mp ((blocks.mem_columns.mp pm).symm.trans (blocks.mem_columns.mp gm))
    have inner := within_topComponent checked (gapSegment order injective p)
    change (gapSegment order injective p).Within (topComponent checked (gapSegment order injective p)).val at inner
    rw [same, ← root] at inner
    exact inner

private theorem Blocks.opposite_pages_at_span_ends
    {blocks : Blocks first x} {i : Fin (blocks.boundaries + 1)}
    (checked : check (drawWord x height) = true)
    (top : ∀ a b : Gap word, blocks.index a = blocks.index b ↔
      topComponent checked (gapSegment order injective a) = topComponent checked (gapSegment order injective b))
    (gm : g ∈ blocks.columns i)
    (highest : ∀ {p}, p ∈ blocks.columns i → p ≠ g → height (gapRun word p) < height (gapRun word g))
    (result : blocks.LocalWallOrder height i) : blocks.ExteriorPortOrder result := by
  intro j k h cj ck enters exits
  exfalso
  have span := spanSidesOpposite_of_check order injective checked g (markerPoint j) (markerPoint k)
    (((blocks.span_edges_at_interfaces checked top gm highest cj).1 enters).symm)
    (((blocks.span_edges_at_interfaces checked top gm highest ck).2 exits).symm)
  change (j.val + 1) % 2 ≠ (k.val + 1) % 2 at span
  omega

/-- The comparisons and exposed ports of a maximal sublevel give the
local order of its separator block. -/
theorem SublevelWallOrder.to_block_order
    {blocks : Blocks first x} {i : Fin (blocks.boundaries + 1)}
    (out : SublevelWallOrder order injective first (gapSegment order injective g))
    (same : sublevelColumns (order := order) (injective := injective) (gapSegment order injective g) =
      blocks.columns i) :
    ∃ result : blocks.LocalWallOrder height i, result.order.coord = out.walls.coord := by
  have included {p} (hp : p ∈ blocks.columns i) : (gapSegment order injective p).Within (gapSegment order injective g) :=
    mem_sublevelColumns.mp (same.symm ▸ hp)
  let walls : PartialWallOrder first word.get (blocks.columns i) := same ▸ out.walls
  have coords : walls.coord = out.walls.coord := by
    generalize blocks.columns i = target at same walls
    subst target
    rfl
  have free (side : Nat) (p : Wall word.length) : walls.Exposed side p ↔ out.walls.Exposed side p := by
    generalize blocks.columns i = target at same walls
    subst target
    rfl
  let result : blocks.LocalWallOrder height i := ⟨walls, by
    intro p q pm qm ov low
    rw [coords]
    exact out.nested (included pm) (included qm) ov low, by
    intro j cross p inc pm a
    have leaves : ¬ RetainedCut (sublevelColumns (order := order) (injective := injective) (gapSegment order injective g)) j := fun kept =>
      cross ((blocks.mem_columns.mp (same ▸ kept.1)).symm.trans (blocks.mem_columns.mp (same ▸ kept.2)))
    exact (free _ _).mpr (out.exposed leaves inc (included pm) a)⟩
  exact ⟨result, coords⟩

/-- A maximal component can supply a local wall order with any
certified enclosing tunnel. Its geometric span determines the folded
pages of its exterior ports. -/
theorem CeilingDecomposition.assembleWithAnchor {enclosingGap : Gap word}
    (shape : CeilingDecomposition order injective g enclosingGap)
    {blocks : Blocks first x} {i : Fin (blocks.boundaries + 1)}
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true)
    (top : ∀ a b : Gap word, blocks.index a = blocks.index b ↔
      topComponent checked (gapSegment order injective a) = topComponent checked (gapSegment order injective b))
    (gm : g ∈ blocks.columns i)
    (highest : ∀ {p}, p ∈ blocks.columns i → p ≠ g → height (gapRun word p) < height (gapRun word g)) :
    ∃ result : blocks.LocalWallOrder height i,
      enclosingGap ∈ blocks.columns i ∧
      (∀ p ∈ blocks.columns i, p ≠ enclosingGap →
        InsideTunnel (coordinateInterval result.order.coord p)
          (coordinateInterval result.order.coord enclosingGap)) ∧ blocks.ExteriorPortOrder result := by
  let cols := sublevelColumns (order := order) (injective := injective) (gapSegment order injective g)
  have same : cols = blocks.columns i := blocks.columns_eq_sublevel checked top gm highest
  have ends {j p} (leaves : ¬ RetainedCut cols j) (inc : GapIncident p j)
      (own : (gapSegment order injective p).Within (gapSegment order injective g)) :
      x (markerPoint j) = (gapSegment order injective g).spanLeft ∨
        x (markerPoint j) = (gapSegment order injective g).spanRight := by
    have pm : p ∈ cols := mem_sublevelColumns.mpr own
    have cross : blocks.index j.castSucc ≠ blocks.index j.succ := by
      intro eq
      apply leaves
      have mem := blocks.mem_columns.mp (same ▸ pm)
      rcases inc with rfl | rfl
      · exact ⟨pm, same.symm ▸ blocks.mem_columns.mpr (mem.trans eq)⟩
      · exact ⟨same.symm ▸ blocks.mem_columns.mpr (mem.trans eq.symm), pm⟩
    have sides : p = rightTunnelColumn word j ∨ p = leftTunnelColumn word j := by
      cases dir : goingRight word j.val <;>
        simpa [GapIncident, rightTunnelColumn, leftTunnelColumn, dir, or_comm] using inc
    obtain ⟨left, right⟩ := blocks.span_edges_at_interfaces checked top gm highest cross
    have iMem := blocks.mem_columns.mp (same ▸ pm)
    rcases sides with rfl | rfl
    · exact Or.inl (left iMem.symm).symm
    · exact Or.inr (right iMem.symm).symm
  obtain ⟨out, enclosing⟩ := CeilingDecomposition.sublevelOrder (first := first) stations checked g
    shape (fun {_ _} leaves inc own _ => Or.inl (ends leaves inc own))
  obtain ⟨result, coords⟩ := out.to_block_order same
  refine ⟨result, same ▸ mem_sublevelColumns.mpr enclosing.owned, ?_,
    blocks.opposite_pages_at_span_ends checked top gm highest result⟩
  intro p pm ne
  rw [coords]
  exact enclosing.inside (mem_sublevelColumns.mp (show p ∈ cols from same.symm ▸ pm)) ne

/-- Assemble a maximal component whose highest gap supplies the enclosing tunnel. -/
theorem CeilingDecomposition.assemble
    (shape : CeilingDecomposition order injective g g)
    {blocks : Blocks first x} {i : Fin (blocks.boundaries + 1)}
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true)
    (top : ∀ a b : Gap word, blocks.index a = blocks.index b ↔
      topComponent checked (gapSegment order injective a) = topComponent checked (gapSegment order injective b))
    (gm : g ∈ blocks.columns i)
    (highest : ∀ {p}, p ∈ blocks.columns i → p ≠ g → height (gapRun word p) < height (gapRun word g)) :
    blocks.HasCheckedComponentOrder order injective i := by
  obtain ⟨result, _, inside, ports⟩ := shape.assembleWithAnchor stations checked top gm highest
  exact blocks.hasCheckedComponentOrder_of_outermost_and_ports top gm highest result inside ports

/-- A decomposition with span-aligned attaching turns is an enclosing
ceiling decomposition. -/
theorem CoveredDecompositionWithBoundaryTurns.toCeilingDecomposition
    (shape : CoveredDecompositionWithBoundaryTurns order injective g) :
    CeilingDecomposition order injective g g := by
  induction shape with
  | turns onlyTurns => exact .turns onlyTurns
  | covered chain _ attaching _ ih =>
    let root (t) := Classical.choose ((gapSegment_bijective order injective).2
      (chain.component t).val.val.ofBelowHeight)
    have atRoot (t) := Classical.choose_spec ((gapSegment_bijective order injective).2
      (chain.component t).val.val.ofBelowHeight)
    refine .ceiling chain root (fun incident => Or.inl (attaching incident)) ?_
    intro t q atQ
    have eq := gapSegment_injective order injective (atQ.trans (atRoot t).symm)
    subst q
    exact ih t _ (atRoot t)

/-- Assemble a maximal component whose attaching turns meet its span
boundaries at every recursive level. -/
theorem CoveredDecompositionWithBoundaryTurns.assemble
    (shape : CoveredDecompositionWithBoundaryTurns order injective g)
    {blocks : Blocks first x} {i : Fin (blocks.boundaries + 1)}
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true)
    (top : ∀ a b : Gap word, blocks.index a = blocks.index b ↔
      topComponent checked (gapSegment order injective a) = topComponent checked (gapSegment order injective b))
    (gm : g ∈ blocks.columns i)
    (highest : ∀ {p}, p ∈ blocks.columns i → p ≠ g → height (gapRun word p) < height (gapRun word g)) :
    blocks.HasCheckedComponentOrder order injective i := by
  exact shape.toCeilingDecomposition.assemble stations checked top gm highest

private noncomputable def contactRootGap (order : WordDrawingOrder x height)
    (injective : Function.Injective height) {g : Gap word}
    (A : CeilingContact (gapSegment order injective g)) : Gap word :=
  Classical.choose ((gapSegment_bijective order injective).2 A.val.val.ofBelowHeight)

private theorem gapSegment_contactRootGap (order : WordDrawingOrder x height)
    (injective : Function.Injective height) {g : Gap word}
    (A : CeilingContact (gapSegment order injective g)) :
    gapSegment order injective (contactRootGap order injective A) = A.val.val.ofBelowHeight :=
  Classical.choose_spec ((gapSegment_bijective order injective).2 A.val.val.ofBelowHeight)

/-- The local attaching condition for a ceiling when its children's
orders may enclose their roots. -/
def CeilingAttachingTurnsCompatible (order : WordDrawingOrder x height)
    (injective : Function.Injective height) (g : Gap word) : Prop :=
  AttachingPortsCompatible order injective g (strictLowerColumns order injective g)
    (fun A : CeilingContact (gapSegment order injective g) => A.val.val.ofBelowHeight) (contactRootGap order injective)

/-- An enclosure choice at one level is supported either by the
usual attachment conditions or by two disjoint ceilings over a base. -/
def LocalCeilingChoice (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (anchor : Gap word → Gap word) (g : Gap word) : Prop :=
  (anchor g = g ∧ AttachingPortsCompatible order injective g (strictLowerColumns order injective g)
    (fun A : CeilingContact (gapSegment order injective g) => A.val.val.ofBelowHeight)
    (fun A => anchor (contactRootGap order injective A))) ∨
  ∃ base, CeilingsWithCommonBase order injective g (anchor g) base (anchor base)

/-- Assemble the ordinary ceiling constructors from certified choices on
all lower contacts. -/
theorem CeilingDecomposition.of_attaching_contacts
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true)
    (enclosing : CeilingContact (gapSegment order injective g) → Gap word)
    (atRoof : AttachingPortsCompatible order injective g (strictLowerColumns order injective g)
      (fun A => A.val.val.ofBelowHeight) enclosing)
    (children : ∀ (A : CeilingContact (gapSegment order injective g)) (q : Gap word),
      gapSegment order injective q = A.val.val.ofBelowHeight →
      CeilingDecomposition order injective q (enclosing A)) :
    CeilingDecomposition order injective g g := by
  classical
  let seg := gapSegment order injective
  by_cases turns : ∀ j : Fin word.length, (seg j.castSucc).Within (seg g) →
    (seg j.succ).Within (seg g) → (word.get j).switchWalls = false
  · exact .turns turns
  by_cases covered : GapCovered x height g
  · obtain ⟨m, ⟨chain⟩⟩ := exists_covered_ceiling_chain order injective stations checked covered
    have same : chain.lowerColumns = strictLowerColumns order injective g :=
      Finset.ext fun _ => (chain.mem_lowerColumns_iff_within checked).trans mem_strictLowerColumns.symm
    refine .ceiling chain (fun t => enclosing (chain.component t)) ?_
      (fun t => children (chain.component t))
    intro j incident
    have root : IncidentCut (strictLowerColumns order injective g) g j := same ▸ incident
    rcases atRoof root with edge | ⟨A, tag, atRoot⟩ | ⟨A, own, unused, sides⟩
    · exact Or.inl edge
    · obtain ⟨t, rfl⟩ := chain.component.surjective A
      exact Or.inr (Or.inl ⟨t, tag, atRoot⟩)
    · obtain ⟨t, rfl⟩ := chain.component.surjective A
      exact Or.inr (Or.inr ⟨t, own, unused, same.symm ▸ sides⟩)
  · have contact : Nonempty (CeilingContact (seg g)) := by
      have pair : ∃ j : Fin word.length, (seg j.castSucc).Within (seg g) ∧ (seg j.succ).Within (seg g) := by
        by_contra none
        exact turns (fun j left right => (none ⟨j, left, right⟩).elim)
      obtain ⟨j, before, after⟩ := pair
      have strict {p : Gap word} (ne : p ≠ g) (own : (seg p).Within (seg g)) :
          p ∈ strictLowerColumns order injective g :=
        mem_strictLowerColumns.mpr ⟨lt_of_le_of_ne own.height_le
          (fun h => ne (gapSegment_injective order injective (own.eq_of_height_eq checked h))), own⟩
      by_cases same : j.castSucc = g
      · have diff : j.succ ≠ g := fun eq => (Fin.castSucc_lt_succ (i := j)).ne (same.trans eq.symm)
        obtain ⟨A, _⟩ := exists_contact_of_mem_strictLowerColumns checked (strict diff after)
        exact ⟨A⟩
      · obtain ⟨A, _⟩ := exists_contact_of_mem_strictLowerColumns checked (strict same before)
        exact ⟨A⟩
    exact .separated covered contact enclosing atRoof children

/-- Local enclosure choices at all sublevels give a recursive
decomposition with those enclosing tunnels. -/
theorem CeilingDecomposition.of_local_choices
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true) (anchor : Gap word → Gap word)
    (fits : ∀ p : Gap word, (gapSegment order injective p).Within (gapSegment order injective g) →
      LocalCeilingChoice order injective anchor p) :
    CeilingDecomposition order injective g (anchor g) := by
  classical
  induction g using (measure fun p : Gap word => (gapSegment order injective p).height).wf.induction with
  | h g ih =>
    let seg := gapSegment order injective
    rcases fits g (Within.refl _) with ⟨atG, atRoof⟩ | ⟨base, pair⟩
    swap
    · apply CeilingDecomposition.pair pair
      have low : (seg base).height < (seg g).height := by
        simpa only [seg, Segment.height, gapSegment_height] using
          (pair.lowerBase base (Within.refl _)).trans pair.lowerCeiling
      have pm : base ∈ sublevelColumns (order := order) (injective := injective) (seg base) :=
        mem_sublevelColumns.mpr (Within.refl _)
      have own : (seg base).Within (seg g) :=
        mem_sublevelColumns.mp (pair.columns ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem pm))
      exact ih base low (fun p inside => fits p (inside.trans own))
    rw [atG]
    have children (A : CeilingContact (seg g)) (q : Gap word)
        (eq : seg q = A.val.val.ofBelowHeight) :
        CeilingDecomposition order injective q (anchor (contactRootGap order injective A)) := by
      have eqQ : contactRootGap order injective A = q :=
        gapSegment_injective order injective ((gapSegment_contactRootGap order injective A).trans eq.symm)
      rw [eqQ]
      have less : (seg q).height < (seg g).height := by
        rw [eq]
        exact (mem_belowHeight.mp A.val.val.runMem).2
      apply ih q less
      intro p own
      change (seg p).Within (seg q) at own
      exact fits p ((eq ▸ own).trans (contact_within_ceiling checked A))
    exact .of_attaching_contacts stations checked _ atRoof children

/-- An interior turn forces an enclosure at its port if the child
cannot accept the turn on an unused page. -/
def ForcesCeilingEnclosure (order : WordDrawingOrder x height)
    (injective : Function.Injective height) (g : Gap word)
    (A : CeilingContact (gapSegment order injective g)) (j : Fin word.length) : Prop :=
  IncidentCut (strictLowerColumns order injective g) g j ∧
    (gapSegment order injective (portColumn g j)).Within A.val.val.ofBelowHeight ∧
    x (markerPoint j) ≠ (gapSegment order injective g).spanLeft ∧
    x (markerPoint j) ≠ (gapSegment order injective g).spanRight ∧
    ¬ (¬ UsesPage (sublevelColumns (order := order) (injective := injective)
      A.val.val.ofBelowHeight) (j.val % 2) ∧
      AttachingTurnFits (x := x) (height := height) (strictLowerColumns order injective g) g j)

/-- A choice of enclosure for each child gives an ordinary ceiling
decomposition if each choice meets every forced port of that child. -/
theorem CeilingDecomposition.of_forced_enclosures
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true)
    (choices : ∀ A : CeilingContact (gapSegment order injective g), ∃ a,
      (∀ q : Gap word, gapSegment order injective q = A.val.val.ofBelowHeight →
        CeilingDecomposition order injective q a) ∧
      ∀ j, ForcesCeilingEnclosure order injective g A j → a = portColumn g j) :
    CeilingDecomposition order injective g g := by
  classical
  choose enclosing evidence ports using choices
  apply CeilingDecomposition.of_attaching_contacts stations checked enclosing ?_ evidence
  intro j incident
  by_cases edge : x (markerPoint j) = (gapSegment order injective g).spanLeft ∨
      x (markerPoint j) = (gapSegment order injective g).spanRight
  · exact Or.inl edge
  obtain ⟨A, owns⟩ := exists_contact_of_mem_strictLowerColumns checked (port_mem incident)
  by_cases unused : ¬ UsesPage (sublevelColumns (order := order) (injective := injective)
      A.val.val.ofBelowHeight) (j.val % 2) ∧
      AttachingTurnFits (x := x) (height := height) (strictLowerColumns order injective g) g j
  · exact Or.inr (Or.inr ⟨A, owns, unused.1, unused.2⟩)
  · have force : ForcesCeilingEnclosure order injective g A j :=
      ⟨incident, owns, fun eq => edge (Or.inl eq), fun eq => edge (Or.inr eq), unused⟩
    exact Or.inr (Or.inl ⟨A, ports A j force, owns⟩)

/-- A minimal sublevel with no assembly retains a ray. Neither the
single-base nor the paired-ceiling construction can use any certified
base enclosure. For the ordinary constructors, some child has
incompatible forced ports or cannot enclose a forced port. -/
def LowestCeilingObstruction (order : WordDrawingOrder x height)
    (injective : Function.Injective height) (g : Gap word) : Prop :=
  let seg := gapSegment order injective
  ∃ p : Gap word, (seg p).Within (seg g) ∧ (∀ a, ¬ CeilingDecomposition order injective p a) ∧
    (∀ q : Gap word, (seg q).Within (seg p) → (seg q).height < (seg p).height →
      ∃ a, CeilingDecomposition order injective q a) ∧
    (∃ j : Fin word.length, (seg j.castSucc).Within (seg p) ∧ (seg j.succ).Within (seg p) ∧
      (word.get j).switchWalls = true) ∧
    (∀ b a, CeilingDecomposition order injective b a →
      (CeilingsOverSingleBase order injective p b a →
        ∃ (j : Fin word.length) (r : Gap word),
          ¬ RetainedCut (sublevelColumns (order := order) (injective := injective) (seg b)) j ∧
          GapIncident r j ∧ (seg r).Within (seg b) ∧
          UsesPage (sublevelColumns (order := order) (injective := injective) (seg b)) (j.val % 2) ∧
          x (markerPoint j) ≠ (seg b).spanLeft ∧ x (markerPoint j) ≠ (seg b).spanRight ∧ a ≠ r) ∧
      ∀ c, ¬ CeilingsWithCommonBase order injective p c b a) ∧
    ∃ (A : CeilingContact (seg p)) (q : Gap word) (j : Fin word.length),
      seg q = A.val.val.ofBelowHeight ∧ ForcesCeilingEnclosure order injective p A j ∧
      ((∃ k, ForcesCeilingEnclosure order injective p A k ∧ portColumn p j ≠ portColumn p k) ∨
        ¬ CeilingDecomposition order injective q (portColumn p j))

/-- Locate the first obstruction from the bottom, where every strict
sublevel already has a certified enclosure. -/
theorem exists_lowest_ceiling_obstruction
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true)
    (missing : ∀ a, ¬ CeilingDecomposition order injective g a) :
    LowestCeilingObstruction order injective g := by
  classical
  let seg := gapSegment order injective
  let bad := Finset.univ.filter fun p : Gap word =>
    (seg p).Within (seg g) ∧ ∀ a, ¬ CeilingDecomposition order injective p a
  have memBad {p : Gap word} : p ∈ bad ↔
      (seg p).Within (seg g) ∧ ∀ a, ¬ CeilingDecomposition order injective p a := by
    simp [bad]
  obtain ⟨p, pm, minHeight⟩ := Finset.exists_min_image bad (fun p => (seg p).height)
    ⟨g, memBad.mpr ⟨Within.refl _, missing⟩⟩
  obtain ⟨within, noShape⟩ := memBad.mp pm
  have below (q : Gap word) (under : (seg q).Within (seg p)) (lt : (seg q).height < (seg p).height) :
      ∃ a, CeilingDecomposition order injective q a := by
    by_contra! none
    exact (not_lt_of_ge (minHeight q (memBad.mpr ⟨under.trans within, none⟩))) lt
  refine ⟨p, within, noShape, below, ?_, ?_, ?_⟩
  · by_contra! noRay
    apply noShape p
    exact .turns fun j left right => Bool.eq_false_iff.mpr (noRay j left right)
  · intro b a base
    refine ⟨?_, fun c pair => noShape c (.pair pair base)⟩
    intro shape
    by_contra! allPorts
    apply noShape p (.singleBase shape ?_ base)
    intro j r leaves inc own used
    by_cases edge : x (markerPoint j) = (seg b).spanLeft ∨ x (markerPoint j) = (seg b).spanRight
    · exact Or.inl edge
    exact Or.inr (allPorts j r leaves inc own used (fun eq => edge (Or.inl eq)) (fun eq => edge (Or.inr eq)))
  · have obstruction : ∃ A : CeilingContact (seg p), ∀ a,
        (∀ q : Gap word, seg q = A.val.val.ofBelowHeight → CeilingDecomposition order injective q a) →
          ∃ j, ForcesCeilingEnclosure order injective p A j ∧ a ≠ portColumn p j := by
      by_contra! choices
      exact noShape p (.of_forced_enclosures stations checked choices)
    obtain ⟨A, blocked⟩ := obstruction
    let q := contactRootGap order injective A
    have root : seg q = A.val.val.ofBelowHeight := gapSegment_contactRootGap order injective A
    have low : (seg q).height < (seg p).height := by
      rw [root]
      exact (mem_belowHeight.mp A.val.val.runMem).2
    obtain ⟨a, shape⟩ := below q (root.symm ▸ contact_within_ceiling checked A) low
    have atChild {a : Gap word} (shape : CeilingDecomposition order injective q a)
        (r : Gap word) (eq : seg r = A.val.val.ofBelowHeight) : CeilingDecomposition order injective r a := by
      rwa [gapSegment_injective order injective (eq.trans root.symm)]
    obtain ⟨j, forced, _⟩ := blocked a (atChild shape)
    refine ⟨A, q, j, root, forced, ?_⟩
    by_cases atPort : CeilingDecomposition order injective q (portColumn p j)
    · exact Or.inl (blocked _ (atChild atPort))
    · exact Or.inr atPort

/-- A component has a recursive assembly whenever each of its
sublevels has compatible attaching turns using their geometric roots. -/
theorem CeilingDecomposition.of_compatible_attaching_turns
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true)
    (fits : ∀ p : Gap word, (gapSegment order injective p).Within (gapSegment order injective g) →
      CeilingAttachingTurnsCompatible order injective p) :
    CeilingDecomposition order injective g g :=
  .of_local_choices stations checked id (fun p own => Or.inl ⟨rfl, fits p own⟩)

/-- A location where the recursive ceiling construction needs a
different wall placement. The turn is interior, attaches below the
child's root, and cannot use the unused-page criterion there. -/
def HasIncompatibleInteriorAttachment (order : WordDrawingOrder x height)
    (injective : Function.Injective height) (g : Gap word) : Prop :=
  ∃ (p : Gap word) (j : Fin word.length) (A : CeilingContact (gapSegment order injective p)),
    (gapSegment order injective p).Within (gapSegment order injective g) ∧
    IncidentCut (strictLowerColumns order injective p) p j ∧
    x (markerPoint j) ≠ (gapSegment order injective p).spanLeft ∧
    x (markerPoint j) ≠ (gapSegment order injective p).spanRight ∧
    (gapSegment order injective (portColumn p j)).Within A.val.val.ofBelowHeight ∧
    gapSegment order injective (portColumn p j) ≠ A.val.val.ofBelowHeight ∧
    (UsesPage (sublevelColumns (order := order) (injective := injective) A.val.val.ofBelowHeight) (j.val % 2) ∨
      ¬ AttachingTurnFits (x := x) (height := height) (strictLowerColumns order injective p) p j)

/-- Failure of the recursive certificates supplies an interior
attachment requiring a new placement at some sublevel. -/
theorem exists_incompatible_interior_attachment
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true)
    (missing : ¬ CeilingDecomposition order injective g g) :
    HasIncompatibleInteriorAttachment order injective g := by
  classical
  by_contra none
  apply missing
  refine CeilingDecomposition.of_compatible_attaching_turns stations checked ?_
  intro p own j turn
  let seg := gapSegment order injective
  by_cases edge : x (markerPoint j) = (seg p).spanLeft ∨ x (markerPoint j) = (seg p).spanRight
  · exact Or.inl edge
  obtain ⟨A, owns⟩ := exists_contact_of_mem_strictLowerColumns checked (port_mem turn)
  by_cases atRoot : seg (portColumn p j) = A.val.val.ofBelowHeight
  · exact Or.inr (Or.inl ⟨A, gapSegment_injective order injective
      ((gapSegment_contactRootGap order injective A).trans atRoot.symm), owns⟩)
  have works : ¬ UsesPage (sublevelColumns (order := order) (injective := injective)
      A.val.val.ofBelowHeight) (j.val % 2) ∧
      AttachingTurnFits (x := x) (height := height) (strictLowerColumns order injective p) p j := by
    constructor
    · intro used
      exact none ⟨p, j, A, own, turn, fun eq => edge (Or.inl eq), fun eq => edge (Or.inr eq),
        owns, atRoot, Or.inl used⟩
    · by_contra unfit
      exact none ⟨p, j, A, own, turn, fun eq => edge (Or.inl eq), fun eq => edge (Or.inr eq),
        owns, atRoot, Or.inr unfit⟩
  exact Or.inr (Or.inr ⟨A, owns, works⟩)

end

/-- A nonempty separator block has a unique highest gap, namely
the geometric root of the common overlap component. -/
private theorem Blocks.exists_highest_gap_of_nonempty
    {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
    {order : WordDrawingOrder x height} {injective : Function.Injective height} {first : Bool}
    (blocks : Blocks first x) {i : Fin (blocks.boundaries + 1)}
    (checked : check (drawWord x height) = true)
    (top : ∀ a b : Gap word, blocks.index a = blocks.index b ↔
      topComponent checked (gapSegment order injective a) = topComponent checked (gapSegment order injective b))
    (nonempty : (blocks.columns i).Nonempty) :
    ∃ g ∈ blocks.columns i, ∀ {p}, p ∈ blocks.columns i → p ≠ g →
      height (gapRun word p) < height (gapRun word g) := by
  obtain ⟨p, pm⟩ := nonempty
  let seg := gapSegment order injective
  let root := topComponent checked (seg p)
  obtain ⟨g, atRoot⟩ := (gapSegment_bijective order injective).2 root.val
  have rootEq : topComponent checked (seg g) = root :=
    topComponent_eq_of_within checked (b := root) (atRoot.symm ▸ Within.refl root.val)
  have gm : g ∈ blocks.columns i :=
    blocks.mem_columns.mpr ((blocks.mem_columns.mp pm).trans ((top p g).mpr rootEq.symm))
  refine ⟨g, gm, ?_⟩
  intro q qm ne
  have same := (top q g).mp ((blocks.mem_columns.mp qm).symm.trans (blocks.mem_columns.mp gm))
  have under := within_topComponent checked (seg q)
  change (seg q).Within (topComponent checked (seg q)).val at under
  rw [same, rootEq, ← atRoot] at under
  have low := lt_of_le_of_ne under.height_le
    (fun eq => ne (gapSegment_injective order injective (under.eq_of_height_eq checked eq)))
  simpa only [seg, Segment.height, gapSegment_height] using low

/-- The components still needed for the joint induction after handling
turn-only components, marked endpoint gaps and uncovered nonterminal gaps. -/
def RemainingOrdersWithSpanSides (word : List Junction) : Prop :=
  ∀ (first : Bool) (x : WordPoint word → Nat) (height : RunIndex word → Nat)
    (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (_stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true) (blocks : Blocks first x),
    (∀ a b : Gap word, blocks.index a = blocks.index b ↔
      topComponent checked (gapSegment order injective a) = topComponent checked (gapSegment order injective b)) →
    ∀ (i : Fin (blocks.boundaries + 1)) (g : Gap word),
      g ∈ blocks.columns i →
      (∀ {p}, p ∈ blocks.columns i → p ≠ g → height (gapRun word p) < height (gapRun word g)) →
      ¬ blocks.InternalTurns i →
      blocks.NoCeilingAssemblyCertificate i order injective _stations checked →
      (¬ CeilingDecomposition order injective g g) →
      HasIncompatibleInteriorAttachment order injective g →
      ¬ Nonempty (CoveredLaterGapOnMaximalFinalRun order injective g) →
      (∀ pre r keep m, drawWord x height = pre ++ [r] → r.marks = keep ++ [m] → g ≠ Fin.last _) →
      (∀ head tail, drawWord x height = head :: tail → head.marks ≠ [] → g ≠ 0) →
      (g = Fin.last word.length → ¬ Nonempty (UncoveredFinalTurnWithEndpointSpan order injective)) →
      (g = Fin.last word.length → ¬ Nonempty (FinalTurnAfterRay order injective)) →
      (g = Fin.last word.length →
        ¬ ∃ shape : FinalTurnWithExposedChildPhase order injective, shape.PortsCompatible blocks i) →
      (g = Fin.last word.length → ¬ Nonempty (CoveredFinalTurnWithOneChild order injective)) →
      (g = Fin.last word.length →
        ¬ ∃ shape : CoveredFinalTurnWithExposedChild order injective, shape.PortsCompatible blocks) →
      (g = 0 → ¬ UncoveredInitialGapWithEndpointSpan order injective) →
      (g = 0 → ¬ CoveredInitialTurnWithOneChild order injective) →
      (g = 0 → ¬ ∃ shape : CoveredInitialTurnWithExposedChild order injective, shape.PortsCompatible blocks) →
      (g = 0 → ¬ Nonempty (UncoveredInitialTurnAtChildRoot order injective)) →
      (¬ GapCovered x height g → g = 0 ∨ g = Fin.last word.length) →
      (∀ w : List Junction, w.length < word.length → CheckedComponentOrders w) →
      (∀ w : List Junction, w.length < word.length → CheckedSpanSides w) →
      blocks.HasCheckedComponentOrder order injective i

/-- Induct on word length with both the component order and the
geometric span parity available for shorter checked words. -/
theorem checkedComponentOrders_and_spanSides_of_remaining
    (orders : ∀ w, RemainingOrdersWithSpanSides w)
    (spans : ∀ w, RemainingSpanSides w) (word : List Junction) :
    CheckedComponentOrders word ∧ CheckedSpanSides word := by
  induction word using (measure (fun w : List Junction => w.length)).wf.induction with
  | h word ih =>
    have smaller : ∀ w : List Junction, w.length < word.length → CheckedComponentOrders w :=
      fun w len => (ih w len).1
    have smallerParity : ∀ w : List Junction, w.length < word.length → CheckedSpanSides w :=
      fun w len => (ih w len).2
    refine ⟨?_,checkedSpanSides_of_remaining_step (spans word) smallerParity⟩
    intro first x height order injective stations checked blocks top i
    apply blocks.hasCheckedComponentOrder_of_ceiling_cases i order injective stations checked top smaller
    intro turns noCertificate
    by_cases empty : ¬ (blocks.columns i).Nonempty
    · exact blocks.hasCheckedComponentOrder_of_no_retained_cuts order injective stations checked top
        (fun _ kept => empty ⟨_,kept.1⟩)
    obtain ⟨g, gm, highest⟩ := blocks.exists_highest_gap_of_nonempty checked top (not_not.mp empty)
    by_cases recursive : CeilingDecomposition order injective g g
    · exact recursive.assemble stations checked top gm (@highest)
    have incompatible := exists_incompatible_interior_attachment stations checked recursive
    by_cases coveredLater : Nonempty (CoveredLaterGapOnMaximalFinalRun order injective g)
    · obtain ⟨shape⟩ := coveredLater
      exact shape.assemble stations checked top gm smaller
    by_cases final : ∃ pre r keep m, drawWord x height = pre ++ [r] ∧ r.marks = keep ++ [m] ∧
        g = Fin.last word.length
    · obtain ⟨pre,r,keep,m,drawn,marks,rfl⟩ := final
      exact blocks.hasCheckedComponentOrder_of_marked_final_gap stations checked top drawn marks gm
        (@highest) smaller smallerParity
    have notMarked pre r keep m (drawn : drawWord x height = pre ++ [r]) (marks : r.marks = keep ++ [m])
        (eq : g = Fin.last word.length) : False := final ⟨pre,r,keep,m,drawn,marks,eq⟩
    by_cases initial : ∃ head tail, drawWord x height = head :: tail ∧ head.marks ≠ [] ∧ g = 0
    · obtain ⟨head,tail,drawn,marked,rfl⟩ := initial
      exact blocks.hasCheckedComponentOrder_of_marked_initial_gap checked top drawn marked gm
        (@highest) smaller smallerParity
    have notInitial head tail (drawn : drawWord x height = head :: tail) (marked : head.marks ≠ [])
        (eq : g = 0) : False := initial ⟨head,tail,drawn,marked,eq⟩
    by_cases anchoredFinal : g = Fin.last word.length ∧ Nonempty (FinalTurnAfterRay order injective)
    · obtain ⟨rfl,⟨shape⟩⟩ := anchoredFinal
      exact shape.assemble stations checked top gm (@highest) smaller smallerParity
    have notAnchoredFinal (atEnd : g = Fin.last word.length)
        (shape : Nonempty (FinalTurnAfterRay order injective)) : False :=
      anchoredFinal ⟨atEnd,shape⟩
    by_cases certifiedFinal : g = Fin.last word.length ∧
        ∃ shape : FinalTurnWithExposedChildPhase order injective, shape.PortsCompatible blocks i
    · obtain ⟨rfl,shape,compatible⟩ := certifiedFinal
      exact shape.assemble stations checked top gm (@highest) compatible smaller
    have notCertifiedFinal (atEnd : g = Fin.last word.length)
        (shape : ∃ shape : FinalTurnWithExposedChildPhase order injective, shape.PortsCompatible blocks i) :
        False := certifiedFinal ⟨atEnd,shape⟩
    by_cases unmarkedFinal : g = Fin.last word.length ∧ Nonempty (UncoveredFinalTurnWithEndpointSpan order injective)
    · obtain ⟨rfl,⟨shape⟩⟩ := unmarkedFinal
      exact shape.assemble stations checked top gm (@highest) smaller smallerParity
    have notUnmarkedFinal (atEnd : g = Fin.last word.length)
        (shape : Nonempty (UncoveredFinalTurnWithEndpointSpan order injective)) : False :=
      unmarkedFinal ⟨atEnd,shape⟩
    by_cases coveredFinal : g = Fin.last word.length ∧ Nonempty (CoveredFinalTurnWithOneChild order injective)
    · obtain ⟨rfl,⟨shape⟩⟩ := coveredFinal
      exact shape.assemble stations checked top gm (@highest) smaller smallerParity
    have notCoveredFinal (atEnd : g = Fin.last word.length)
        (shape : Nonempty (CoveredFinalTurnWithOneChild order injective)) : False :=
      coveredFinal ⟨atEnd,shape⟩
    by_cases coveredPort : g = Fin.last word.length ∧
        ∃ shape : CoveredFinalTurnWithExposedChild order injective, shape.PortsCompatible blocks
    · obtain ⟨rfl,shape,compatible⟩ := coveredPort
      exact shape.assemble stations checked top gm (@highest) compatible smaller
    have notCoveredPort (atEnd : g = Fin.last word.length)
        (shape : ∃ shape : CoveredFinalTurnWithExposedChild order injective, shape.PortsCompatible blocks) : False :=
      coveredPort ⟨atEnd,shape⟩
    by_cases alignedInitial : g = 0 ∧ UncoveredInitialGapWithEndpointSpan order injective
    · obtain ⟨rfl,shape⟩ := alignedInitial
      exact shape.assemble checked top gm (@highest) smaller smallerParity
    have notAlignedInitial (atStart : g = 0) (shape : UncoveredInitialGapWithEndpointSpan order injective) :
        False := alignedInitial ⟨atStart,shape⟩
    by_cases coveredInitial : g = 0 ∧ CoveredInitialTurnWithOneChild order injective
    · obtain ⟨rfl,shape⟩ := coveredInitial
      exact shape.assemble checked top gm (@highest) smaller smallerParity
    have notCoveredInitial (atStart : g = 0) (shape : CoveredInitialTurnWithOneChild order injective) : False :=
      coveredInitial ⟨atStart,shape⟩
    by_cases coveredInitialPort : g = 0 ∧
        ∃ shape : CoveredInitialTurnWithExposedChild order injective, shape.PortsCompatible blocks
    · obtain ⟨rfl,shape,fits⟩ := coveredInitialPort
      exact shape.assemble checked top gm (@highest) fits smaller smallerParity
    have notCoveredInitialPort (atStart : g = 0)
        (shape : ∃ shape : CoveredInitialTurnWithExposedChild order injective, shape.PortsCompatible blocks) : False :=
      coveredInitialPort ⟨atStart,shape⟩
    by_cases anchoredInitial : g = 0 ∧ Nonempty (UncoveredInitialTurnAtChildRoot order injective)
    · obtain ⟨rfl,⟨shape⟩⟩ := anchoredInitial
      exact shape.assemble checked top gm (@highest) smaller smallerParity
    have notAnchoredInitial (atStart : g = 0) (shape : Nonempty (UncoveredInitialTurnAtChildRoot order injective)) :
        False := anchoredInitial ⟨atStart,shape⟩
    by_cases endGap : g = 0 ∨ g = Fin.last word.length
    swap
    · by_cases covered : GapCovered x height g
      · exact orders word first x height order injective stations checked blocks top i g gm (@highest)
          turns noCertificate recursive incompatible coveredLater notMarked notInitial notUnmarkedFinal notAnchoredFinal notCertifiedFinal notCoveredFinal notCoveredPort notAlignedInitial notCoveredInitial notCoveredInitialPort notAnchoredInitial (fun h => (h covered).elim) smaller smallerParity
      · have inside : 0 < g.val ∧ g.val < word.length := by
          have lo : g.val ≠ 0 := fun eq => endGap (Or.inl (Fin.ext eq))
          have hi : g.val ≠ word.length := fun eq => endGap (Or.inr (Fin.ext eq))
          have le := Nat.le_of_lt_succ g.isLt
          omega
        exact blocks.hasCheckedComponentOrder_of_uncovered_nonterminal_of_smaller_span_parities
          stations checked top gm (@highest) inside covered smaller smallerParity
    exact orders word first x height order injective stations checked blocks top i g gm (@highest)
      turns noCertificate recursive incompatible coveredLater notMarked notInitial notUnmarkedFinal notAnchoredFinal notCertifiedFinal notCoveredFinal notCoveredPort notAlignedInitial notCoveredInitial notCoveredInitialPort notAnchoredInitial (fun _ => endGap) smaller smallerParity

private theorem flatFoldable_of_maximal_block_orders {first : Bool}
    {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
    (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true)
    (orders : ∀ (blocks : Blocks first x),
      (∀ a b : Gap word, blocks.index a = blocks.index b ↔
        topComponent checked (gapSegment order injective a) = topComponent checked (gapSegment order injective b)) →
      ∀ (i : Fin (blocks.boundaries + 1)) (g : Gap word), g ∈ blocks.columns i →
        (∀ {p}, p ∈ blocks.columns i → p ≠ g → height (gapRun word p) < height (gapRun word g)) →
        Nonempty (blocks.LocalWallOrder height i)) :
    FlatFoldable (Assignment.fromJunctions first word.get) := by
  classical
  obtain ⟨blocks, top⟩ := exists_blocks first order injective stations checked
  have assemble (i : Fin (blocks.boundaries + 1)) :
      ∃ result : blocks.LocalWallOrder height i, blocks.ExteriorPortOrder result := by
    by_cases nonempty : (blocks.columns i).Nonempty
    · obtain ⟨g, gm, highest⟩ := blocks.exists_highest_gap_of_nonempty checked top nonempty
      obtain ⟨result⟩ := orders blocks top i g gm (@highest)
      exact ⟨result, blocks.opposite_pages_at_span_ends checked top gm (@highest) result⟩
    · obtain ⟨result, _, ports⟩ := blocks.hasCheckedComponentOrder_of_no_retained_cuts (i := i)
        order injective stations checked top (fun _ kept => nonempty ⟨_, kept.1⟩)
      exact ⟨result, ports⟩
  choose result ports using assemble
  obtain ⟨layout, _⟩ := blocks.exists_layout_of_local_wall_orders injective result (by
    intro j k parity jCross kCross face
    exact (ports (blocks.index (rightTunnelColumn word j))) parity jCross kCross rfl face.symm)
  exact (flatFoldable_iff_tunnelWallOrder first word.get).mpr ⟨layout⟩

/-- Maximal sublevel orders give a static fold. Their overlap
comparisons and exposed interfaces suffice for global assembly. -/
theorem flatFoldable_of_maximal_sublevel_orders {first : Bool}
    {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
    (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true)
    (orders : ∀ g : Gap word, (gapSegment order injective g).IsTop →
      Nonempty (SublevelWallOrder order injective first (gapSegment order injective g))) :
    FlatFoldable (Assignment.fromJunctions first word.get) := by
  apply flatFoldable_of_maximal_block_orders order injective stations checked
  intro blocks top i g gm highest
  have maximal : (gapSegment order injective g).IsTop :=
    (blocks.highest_gap_eq_top_root checked top gm (@highest)).symm ▸
      (topComponent checked (gapSegment order injective g)).property
  obtain ⟨out⟩ := orders g maximal
  obtain ⟨result, _⟩ := out.to_block_order (blocks.columns_eq_sublevel checked top gm (@highest))
  exact ⟨result⟩

/-- Decompositions of the maximal components can use any enclosing
gap, including a ceiling below the highest gap. -/
theorem flatFoldable_of_ceiling_decompositions {first : Bool}
    {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
    (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true)
    (shapes : ∀ g : Gap word, (gapSegment order injective g).IsTop →
      ∃ enclosing, CeilingDecomposition order injective g enclosing) :
    FlatFoldable (Assignment.fromJunctions first word.get) := by
  apply flatFoldable_of_maximal_block_orders order injective stations checked
  intro blocks top i g gm highest
  have maximal : (gapSegment order injective g).IsTop :=
    (blocks.highest_gap_eq_top_root checked top gm (@highest)).symm ▸
      (topComponent checked (gapSegment order injective g)).property
  obtain ⟨_, shape⟩ := shapes g maximal
  obtain ⟨result, _, _, _⟩ := shape.assembleWithAnchor stations checked top gm (@highest)
  exact ⟨result⟩

/-- Compatible enclosure choices at every sublevel of a checked
drawing give a static fold. -/
theorem flatFoldable_of_local_ceiling_choices {first : Bool}
    {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
    (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true) {anchor : Gap word → Gap word}
    (choices : ∀ p : Gap word, LocalCeilingChoice order injective anchor p) :
    FlatFoldable (Assignment.fromJunctions first word.get) :=
  flatFoldable_of_ceiling_decompositions order injective stations checked
    (fun g _ => ⟨anchor g, .of_local_choices stations checked anchor (fun p _ => choices p)⟩)

/-- A checked drawing with exposed wall orders for all its maximal
overlap components. -/
def HasMaximalSublevelOrderDrawing (w : List Junction) : Prop :=
  ∃ (x : WordPoint w → Nat) (height : RunIndex w → Nat)
    (order : WordDrawingOrder x height) (injective : Function.Injective height),
    (∀ {s t}, IsStation w s → x s = x t → s = t) ∧
    check (drawWord x height) = true ∧
    ∀ g : Gap w, (gapSegment order injective g).IsTop →
      Nonempty (SublevelWallOrder order injective false (gapSegment order injective g))

/-- For soundness it suffices to find one checked drawing whose
maximal overlap components have exposed wall orders. -/
theorem solveAssignment_sound_of_maximal_sublevel_orders
    (drawings : ∀ w : List Junction, solveWordCached w = true → HasMaximalSublevelOrderDrawing w) :
    ∀ {n : Nat} (mv : Assignment (n + 1)), solveAssignment mv = true → FlatFoldable mv := by
  apply solveAssignment_sound_iff_word.mpr
  intro w accepted
  obtain ⟨x, height, order, injective, stations, checked, orders⟩ := drawings w accepted
  exact flatFoldable_of_maximal_sublevel_orders order injective stations checked orders

/-- The two residual ceiling obligations suffice for soundness of the
cached solver. -/
theorem solveAssignment_sound_of_remaining_ceiling_cases
    (orders : ∀ w, RemainingOrdersWithSpanSides w)
    (spans : ∀ w, RemainingSpanSides w)
    {n : Nat} (mv : Assignment (n + 1)) (accepted : solveAssignment mv = true) : FlatFoldable mv :=
  solveAssignment_sound_of_checkedComponentOrders
    (fun word => (checkedComponentOrders_and_spanSides_of_remaining orders spans word).1) mv accepted

/-- Diagram span parity is unconditional, so soundness reduces to
the remaining ceiling wall orders. -/
theorem solveAssignment_sound_of_remaining_orders
    (orders : ∀ w, RemainingOrdersWithSpanSides w)
    {n : Nat} (mv : Assignment (n + 1)) (accepted : solveAssignment mv = true) : FlatFoldable mv :=
  solveAssignment_sound_of_remaining_ceiling_cases orders
    (checkedSpanSides_iff_remaining.mp checkedSpanSides) mv accepted

/-- The word-length induction handles terminal rays before
passing the remaining components to its callback. -/
theorem checkedComponentOrders_of_remaining_after_terminal_ray
    (remaining : ∀ (word : List Junction) first (x : WordPoint word → Nat) (height : RunIndex word → Nat)
      (order : WordDrawingOrder x height) (injective : Function.Injective height)
      (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
      (checked : check (drawWord x height) = true) (blocks : Blocks first x),
      (∀ a b : Gap word, blocks.index a = blocks.index b ↔
        topComponent checked (gapSegment order injective a) = topComponent checked (gapSegment order injective b)) →
      ∀ i, ¬ blocks.InternalTurns i →
        ¬ blocks.HasCeilingOverSingleLowerRun height i →
        ¬ Nonempty (blocks.SpanningCoveredCeiling i order injective stations checked) →
        ¬ Nonempty (blocks.AlignedCoveredCeiling i order injective stations checked) →
        ¬ Nonempty (blocks.CutFreeUncoveredCeiling i order injective) →
        ¬ Nonempty (blocks.UncoveredChainCeiling i order injective stations checked) →
        ¬ Nonempty (blocks.TerminalPrefixCeiling i order injective) →
        ¬ Nonempty (blocks.FinalRunPrefixCeiling i order injective) →
        ¬ Nonempty (blocks.CoveredFinalRunPrefixCeiling i order injective) →
        ¬ Nonempty (blocks.NonterminalCeilingWithSeparatedPorts height i) →
        ¬ Nonempty (blocks.CoveredFinalRayWithLeftPorts (height := height) i) →
        ¬ Nonempty (blocks.CoveredTerminalRayCeiling i order injective) →
        ¬ Nonempty (blocks.UncoveredTerminalRayCeiling i order injective) →
        (∀ short : List Junction, short.length < word.length → CheckedComponentOrders short) →
        blocks.HasCheckedComponentOrder order injective i) :
    ∀ word, CheckedComponentOrders word := by
  apply checkedComponentOrders_of_remaining
  intro word first x height order injective stations checked blocks top i
    turns single spanning aligned cutFree chain terminal finalRun coveredFinal nonterminal smaller
  by_cases leftPorts : Nonempty (blocks.CoveredFinalRayWithLeftPorts (height := height) i)
  · obtain ⟨shape⟩ := leftPorts
    exact shape.assemble stations checked top smaller
  by_cases covered : Nonempty (blocks.CoveredTerminalRayCeiling i order injective)
  · obtain ⟨shape⟩ := covered
    exact blocks.hasCheckedComponentOrder_of_covered_terminal_ray stations checked top shape smaller
  by_cases uncovered : Nonempty (blocks.UncoveredTerminalRayCeiling i order injective)
  · obtain ⟨shape⟩ := uncovered
    exact blocks.hasCheckedComponentOrder_of_uncovered_terminal_ray stations checked top shape smaller
  · exact remaining word first x height order injective stations checked blocks top i
      turns single spanning aligned cutFree chain terminal finalRun coveredFinal nonterminal leftPorts covered uncovered smaller

/-- In the ceiling-order reduction, lower-component phase proofs
supply the entire span-parity obligation. -/
theorem solveAssignment_sound_of_remaining_orders_and_lower_visible_phases
    (orders : ∀ w, RemainingOrdersWithSpanSides w)
    (phases : ∀ w, RemainingLowerVisiblePhases w)
    {n : Nat} (mv : Assignment (n + 1)) (accepted : solveAssignment mv = true) : FlatFoldable mv :=
  solveAssignment_sound_of_remaining_ceiling_cases orders
    (checkedSpanSides_iff_remaining.mp fun w => checkedSpanSides_of_remaining_lower_visible_phases (phases w))
    mv accepted

end MapFolding.ComponentAssembly
