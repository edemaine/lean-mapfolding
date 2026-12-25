import MapFolding.RetainedComponent
import MapFolding.OrientationComponents

/-! Remove a maximal first run, then inherit the orders of the lower
components from the shorter suffix. -/

namespace MapFolding.RayDiagram

/-- Deleting the first run preserves the connections between the
remaining runs. The new starting station was a turn in the original. -/
theorem RunConnections.tail {r : Run} {tail : List Run} (path : RunConnections (r :: tail)) :
    RunConnections tail := by
  cases tail with
  | nil => exact ⟨by simp [stationAbscissas], by simp, by simp⟩
  | cons next rest =>
    have atStart : r.finish = next.start := by
      have join := path.connectors r next (by simp)
      simp only [joins, Bool.and_eq_true, beq_iff_eq] at join
      exact join.1.1
    have stations : stationAbscissas (r :: next :: rest) =
        r.start :: stationAbscissas (next :: rest) := by simp [stationAbscissas, atStart]
    refine ⟨(List.nodup_cons.mp (stations ▸ path.stations)).2, ?_, ?_⟩
    · intro a b mem
      have whole := path.connectors a b (by simp only [List.tail_cons, List.zip_cons_cons, List.mem_cons]; exact Or.inr mem)
      simp only [joins, List.all_cons, Bool.and_eq_true] at whole ⊢
      exact ⟨whole.1, whole.2.2⟩
    · intro s sm mark marked h
      exact path.marks s (List.mem_cons_of_mem _ sm) mark marked (stations.symm ▸ List.mem_cons_of_mem _ h)

/-- If every gap of the first run is maximal, the later runs retain
their matching and balance checks after deleting that run. -/
theorem RunConditions.tail_of_maximal_first_run {r : Run} {tail : List Run}
    (checked : check (r :: tail) = true)
    (maximal : ∀ s : Segment (r :: tail), s.run = r → s.IsTop) : RunConditions tail := by
  have relist : (r :: tail).Perm (tail ++ [r]) :=
    List.perm_append_comm (l₁ := [r]) (l₂ := tail)
  apply ((RunConditions.of_check checked).perm relist).prefix_of_no_lower_overlap
  intro t tm s sm below
  have eq := List.mem_singleton.mp sm
  subst s
  by_contra! ov
  have within (q : Run) (qm : q ∈ r :: tail) : q.left < q.right := by
    have ne := q.start_ne_finish (List.all_eq_true.mp (ordered_of_check checked) q qm)
    simp only [Run.left, Run.right, Nat.min_def, Nat.max_def]
    split <;> omega
  have rMem : r ∈ r :: tail := by simp
  have tMem : t ∈ r :: tail := List.mem_cons_of_mem _ tm
  let x := max r.left t.left
  obtain ⟨a, b, piece, lo, hi⟩ := r.segment_covering_unit (x := x)
    (le_max_left _ _) (max_lt (within r rMem) ov.1)
  obtain ⟨c, d, piece', lo', hi'⟩ := t.segment_covering_unit (x := x)
    (le_max_right _ _) (max_lt ov.2 (within t tMem))
  let p : Segment (r :: tail) := ⟨r, a, b, rMem, piece⟩
  let q : Segment (r :: tail) := ⟨t, c, d, tMem, piece'⟩
  have contains : p.Within q := .of_overlap below.le ⟨lo.trans_lt hi', lo'.trans_lt hi⟩
  exact below.ne (congrArg Segment.height (maximal p rfl q contains))

/-- The suffix of a maximal first run satisfies the full diagram
checks after orienting it to the right. -/
theorem check_suffix_of_maximal_first_run {r : Run} {tail : List Run} {bound : Nat}
    (checked : check (r :: tail) = true)
    (nonempty : tail ≠ [])
    (within : ∀ s ∈ tail, ∀ x ∈ s.points, x ≤ bound)
    (maximal : ∀ s : Segment (r :: tail), s.run = r → s.IsTop) :
    check (orientRight tail bound) = true :=
  check_orientRight within (RunConnections.of_check checked).tail
    (RunConditions.tail_of_maximal_first_run checked maximal) nonempty

end MapFolding.RayDiagram

namespace MapFolding.RayDiagram.Segment

variable {r : Run} {tail : List Run}

/-- Regard a segment of the suffix as a segment of the whole drawing. -/
def ofTail (s : Segment tail) : Segment (r :: tail) :=
  ⟨s.run, s.left, s.right, List.mem_cons_of_mem _ s.runMem, s.segmentMem⟩

/-- Restrict a segment whose run survives in the suffix. -/
def toTail (s : Segment (r :: tail)) (kept : s.run ∈ tail) : Segment tail :=
  ⟨s.run, s.left, s.right, kept, s.segmentMem⟩

@[simp] theorem ofTail_toTail (s : Segment (r :: tail)) (kept : s.run ∈ tail) :
    (s.toTail kept).ofTail = s := by cases s; rfl

/-- Adding the first run shifts the traversal indices of suffix gaps
by the number of gaps on that run. -/
theorem ofColumn_ofTail (checked : check (r :: tail) = true) {j : Nat} (hj : j < (all tail).length)
    (p : Fin ((RayDiagram.word (r :: tail)).length + 1)) (index : p.val = r.marks.length + 1 + j) :
    ((all tail)[j]'hj).ofTail = ofColumn checked p := by
  let data {runs : List Run} (s : Segment runs) := (s.height, s.traversalEndpoints)
  let lead := (r.points.zip r.points.tail).map (r.height, ·)
  have length : lead.length = r.marks.length + 1 := by
    simp [lead, Run.points, List.length_zip]
  have read : (all (r :: tail)).map data = lead ++ (all tail).map data := by
    change ((all (r :: tail)).map fun s => (s.run.height, s.traversalEndpoints)) =
      lead ++ ((all tail).map fun s => (s.run.height, s.traversalEndpoints))
    rw [all_traversalData, all_traversalData]
    rfl
  have fullBound : p.val < (all (r :: tail)).length := by
    rw [all_length (by simp)]
    exact p.isLt
  have atP := congrArg (fun xs : List (Nat × Nat × Nat) => xs[p.val]?) read
  have atTail : (lead ++ (all tail).map data)[p.val]? = some (data ((all tail)[j]'hj)) := by
    have before : lead.length ≤ p.val := by omega
    rw [List.getElem?_append_right before, show p.val - lead.length = j by omega,
      List.getElem?_map, List.getElem?_eq_getElem hj]
    rfl
  have atWhole : ((all (r :: tail)).map data)[p.val]? = some (data (ofColumn checked p)) := by
    rw [List.getElem?_map, List.getElem?_eq_getElem fullBound]
    rfl
  have same := Option.some.inj (atTail.symm.trans (atP.symm.trans atWhole))
  exact eq_of_traversalData (RunConditions.of_check checked) (congrArg Prod.fst same) (congrArg Prod.snd same)

/-- After orienting the suffix, the same traversal index still reads
the suffix segment corresponding to the original column. -/
theorem orientRight_ofColumn_ofTail {bound : Nat}
    (checked : check (r :: tail) = true)
    (valid : check (orientRight tail bound) = true)
    (e : Segment tail ≃ Segment (orientRight tail bound))
    (traversal : ∀ (i : Nat) (old : i < (all tail).length) (new : i < (all (orientRight tail bound)).length),
      e ((all tail)[i]'old) = (all (orientRight tail bound))[i]'new)
    (u : Fin ((RayDiagram.word (orientRight tail bound)).length + 1))
    (p : Fin ((RayDiagram.word (r :: tail)).length + 1)) (index : p.val = r.marks.length + 1 + u.val) :
    (e.symm (ofColumn valid u)).ofTail = ofColumn checked p := by
  have newBound : u.val < (all (orientRight tail bound)).length := by
    rw [all_length (fun eq => by simp [eq, check, simpleCenterline] at valid)]
    exact u.isLt
  have oldBound : u.val < (all tail).length := orientRight_length tail bound ▸ newBound
  have original : e ((all tail)[u.val]'oldBound) = ofColumn valid u := traversal _ oldBound newBound
  rw [← original, Equiv.symm_apply_apply]
  exact ofColumn_ofTail checked oldBound p index

end MapFolding.RayDiagram.Segment

namespace MapFolding.RayDiagram.Segment

variable {r : Run} {tail : List Run} {bound : Nat}

/-- Lower components under a maximal gap of the first run become
maximal components in the oriented suffix. -/
theorem topComponent_suffix_eq_iff_connected_below_root
    (checked : check (r :: tail) = true) (valid : check (orientRight tail bound) = true)
    (e : Segment tail ≃ Segment (orientRight tail bound))
    (heights : ∀ s, (e s).height = s.height)
    (overlaps : ∀ s t, (e s).Overlaps (e t) ↔ s.Overlaps t)
    {root : Segment (r :: tail)} (run : root.run = r) (maximal : root.IsTop)
    {a b : Segment tail} (under : (a.ofTail (r := r)).Within root) :
    topComponent valid (e a) = topComponent valid (e b) ↔
      ConnectedBelow (root.height - 1) (a.ofTail (r := r)) (b.ofTail (r := r)) := by
  have lifts (s t : Segment tail) (inside : (e s).Within (e t)) : (s.ofTail (r := r)).Within (t.ofTail (r := r)) := by
    have edge (u v : Segment (orientRight tail bound)) (h : u.OverlapsBelow t.height v) :
        ((e.symm u).ofTail (r := r)).OverlapsBelow t.height (e.symm v).ofTail := by
      have same : (e (e.symm u)).OverlapsBelow t.height (e (e.symm v)) := by simpa using h
      change (e.symm u).OverlapsBelow t.height (e.symm v)
      simpa only [OverlapsBelow, heights, overlaps] using same
    have path : Relation.ReflTransGen (OverlapsBelow t.height) (e s) (e t) := heights t ▸ inside.2.2
    have lifted := Relation.ReflTransGen.lift (fun u => (e.symm u).ofTail) (fun {u v} h => edge u v h) _ _ path
    have lower : s.height ≤ t.height := by simpa only [heights] using inside.1
    have restored : Relation.ReflTransGen (OverlapsBelow t.height) (s.ofTail (r := r)) t.ofTail := by
      simpa only [Function.onFun, Equiv.symm_apply_apply] using lifted
    exact ⟨lower, le_rfl, restored⟩
  have removed : r ∉ tail := by
    have nd := heights_nodup_of_check checked
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at nd
    exact fun mem => nd.1 ⟨r, mem, rfl⟩
  constructor
  · intro same
    obtain ⟨c, insideA, insideB⟩ := (topComponent_eq_iff_common_container valid).mp same
    let t := e.symm c
    have sa : (a.ofTail (r := r)).Within t.ofTail := lifts a t (by simpa [t] using insideA)
    have sb : (b.ofTail (r := r)).Within t.ofTail := lifts b t (by simpa [t] using insideB)
    have different : t.ofTail (r := r) ≠ root := by
      intro eq
      have mem : (t.ofTail (r := r)).run ∈ tail := t.runMem
      rw [eq, run] at mem
      exact removed mem
    have toward := (sa.containers_chain under).resolve_right (fun backwards =>
      different ((maximal _ backwards).symm))
    have lower : t.height < root.height := lt_of_le_of_ne toward.height_le (fun same =>
      different (toward.eq_of_height_eq checked same))
    exact (ConnectedBelow.trans sa sb.symm).mono (Nat.le_pred_of_lt lower)
  · intro connected
    have positive : 0 < root.height := by
      have different : a.ofTail (r := r) ≠ root := by
        intro eq
        have mem : (a.ofTail (r := r)).run ∈ tail := a.runMem
        rw [eq, run] at mem
        exact removed mem
      exact Nat.zero_lt_of_lt (lt_of_le_of_ne under.height_le
        (fun same => different (under.eq_of_height_eq checked same)))
    have kept {s : Segment (r :: tail)} (low : s.height ≤ root.height - 1) : s.run ∈ tail := by
      rcases List.mem_cons.mp s.runMem with eq | mem
      · have same : s.height = root.height := congrArg Run.height (eq.trans run.symm)
        omega
      · exact mem
    have surviving {s : Segment (r :: tail)}
        (path : Relation.ReflTransGen (OverlapsBelow (root.height - 1)) (a.ofTail (r := r)) s)
        (low : s.height ≤ root.height - 1) :
        topComponent valid (e a) = topComponent valid (e (s.toTail (kept low))) := by
      induction path with
      | refl => rfl
      | @tail u v _ step ih =>
        let p := e (u.toTail (kept step.1))
        let q := e (v.toTail (kept step.2.1))
        have ov : p.Overlaps q := (overlaps _ _).mpr step.2.2
        have same : topComponent valid p = topComponent valid q := by
          apply (topComponent_eq_iff_common_container valid).mpr
          rcases le_total p.height q.height with lo | hi
          · exact ⟨q, Within.of_overlap lo ov, Within.refl _⟩
          · exact ⟨p, Within.refl _, Within.of_overlap hi ov.symm⟩
        exact (ih step.1).trans same
    exact surviving connected.2.2 connected.2.1

end MapFolding.RayDiagram.Segment

namespace MapFolding.ComponentAssembly

open GluingCandidate RayDiagram RayDiagram.Segment RayFaceAccounting
  StackAssembly TunnelInsertion

private def initialRunLetters (r : Run) (tail : List Run) : List Junction :=
  RayDiagram.word [r] ++ tail.head?.toList.map (fun next => if next.height < r.height then Junction.east else .west)

private theorem word_cons_initial_run (r : Run) (tail : List Run) :
    RayDiagram.word (r :: tail) = initialRunLetters r tail ++ RayDiagram.word tail := by
  cases tail <;> simp [initialRunLetters, RayDiagram.word]

private theorem initialRunLetters_length (r : Run) {tail : List Run} (nonempty : tail ≠ []) :
    (initialRunLetters r tail).length = r.marks.length + 1 := by
  cases tail <;> simp_all [initialRunLetters, RayDiagram.word]

/-- A traversal index belongs to a retained run exactly when it
comes after the initial run's own gaps. -/
private theorem column_run_mem_tail_iff {r : Run} {tail : List Run}
    (checked : check (r :: tail) = true) (nonempty : tail ≠ [])
    (q : Gap (RayDiagram.word (r :: tail))) :
    (Segment.ofColumn checked q).run ∈ tail ↔ r.marks.length + 1 ≤ q.val := by
  have length : (RayDiagram.word (r :: tail)).length = r.marks.length + 1 + (RayDiagram.word tail).length := by
    rw [word_cons_initial_run, List.length_append, initialRunLetters_length _ nonempty]
  have size := Segment.all_length nonempty
  constructor
  · intro kept
    let s := (Segment.ofColumn checked q).toTail kept
    obtain ⟨j, hj, reads⟩ := List.mem_iff_getElem.mp (Segment.mem_all s)
    let p : Gap (RayDiagram.word (r :: tail)) := ⟨r.marks.length + 1 + j, by omega⟩
    have atP := Segment.ofColumn_ofTail checked hj p rfl
    rw [reads, ofTail_toTail] at atP
    have equal := Segment.ofColumn_injective checked atP
    have values : q.val = r.marks.length + 1 + j := congrArg Fin.val equal
    omega
  · intro past
    let j := q.val - (r.marks.length + 1)
    have bound := q.isLt
    have hj : j < (Segment.all tail).length := by dsimp [j]; omega
    have atQ := Segment.ofColumn_ofTail checked hj q (Nat.add_sub_of_le past).symm
    exact congrArg Segment.run atQ ▸ ((Segment.all tail)[j]'hj).runMem

/-- A child of a maximal first run can inherit its wall order from the
normalized suffix. Only the port at the deleted turn is new. -/
theorem RayChainPartition.exists_child_order_of_maximal_first_run
    {r : Run} {tail : List Run} {first : Bool}
    {x : WordPoint (RayDiagram.word (r :: tail)) → Nat}
    {height : RunIndex (RayDiagram.word (r :: tail)) → Nat}
    {columns : Finset (Gap (RayDiagram.word (r :: tail)))} {count : Nat}
    (chain : RayChainPartition first x columns count) {child : Fin (count + 1)}
    (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (drawn : drawWord x height = r :: tail)
    (whole : check (r :: tail) = true) (nonempty : tail ≠ [])
    (root : Segment (r :: tail)) (run : root.run = r)
    (firstTop : ∀ s : Segment (r :: tail), s.run = r → s.IsTop)
    (p : Gap (RayDiagram.word (r :: tail))) (under : (Segment.ofColumn whole p).Within root)
    (nonroot : (Segment.ofColumn whole p).height < root.height)
    (component : ∀ q, q ∈ chain.part child ↔
      ConnectedBelow (root.height - 1) (Segment.ofColumn whole p) (Segment.ofColumn whole q))
    (attached : ∀ p ∈ chain.part child, p.val = r.marks.length + 1 →
      (∀ q ∈ chain.part child, q ≠ p → height (gapRun _ q) < height (gapRun _ p)) ∨
      (∀ j : Fin (RayDiagram.word (r :: tail)).length, RetainedCut (chain.part child) j →
        j.val % 2 ≠ r.marks.length % 2))
    (shorter : CheckedComponentOrders (RayDiagram.word tail)) :
    Nonempty (chain.ChildOrder height child) := by
  let long := RayDiagram.word (r :: tail)
  let bound := (abscissas tail).toFinset.sup id
  have within (s : Run) (sm : s ∈ tail) (x : Nat) (point : x ∈ s.points) : x ≤ bound :=
    Finset.le_sup (f := id) (List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨s, sm, point⟩))
  let normalized := orientRight tail bound
  let short := RayDiagram.word normalized
  have wordEq : short = RayDiagram.word tail := word_orientRight tail bound
  have words : long = initialRunLetters r tail ++ short := by rw [wordEq]; exact word_cons_initial_run r tail
  have offset := initialRunLetters_length r nonempty
  have length : long.length = r.marks.length + 1 + short.length := by
    rw [words, List.length_append, offset]
  let interval : JunctionInterval long.length short.length := ⟨r.marks.length + 1, by omega⟩
  have letters : interval.letters long.get = short.get := by
    funext j
    have index : (interval.junction j).val = r.marks.length + 1 + j.val := rfl
    apply Option.some.inj
    calc
      some (interval.letters long.get j) = long[(interval.junction j).val]? :=
        (List.getElem?_eq_getElem (interval.junction j).isLt).symm
      _ = short[j.val]? := by rw [index, words, ← offset, List.getElem?_append_right (by omega)]; simp
      _ = some (short.get j) := List.getElem?_eq_getElem j.isLt
  have conex := (RunConnections.of_check whole).tail
  have conditions := RunConditions.tail_of_maximal_first_run whole firstTop
  have valid : check normalized = true := check_orientRight within conex conditions nonempty
  obtain ⟨e, heights, overlap, _, traversal⟩ := exists_orientRight_equiv within conex conditions nonempty
  obtain ⟨xs, hs, ord, inj, stations, drawing⟩ := exists_indexed_drawing_of_check valid
  have drawnShort : check (drawWord xs hs) = true := drawing.symm ▸ valid
  have oldGap (q : Gap long) : cast (congrArg Segment drawn) (gapSegment order injective q) =
      Segment.ofColumn whole q := by rw [CeilingCut.cast_gapSegment_eq_ofColumn order injective whole drawn]; congr 1
  have newGap (q : Gap short) : cast (congrArg Segment drawing) (gapSegment ord inj q) =
      Segment.ofColumn valid q := by rw [CeilingCut.cast_gapSegment_eq_ofColumn ord inj valid drawing]; congr 1
  let shortSeg (q : Gap short) := e.symm (Segment.ofColumn valid q)
  have atOld (q : Gap short) : (shortSeg q).ofTail = Segment.ofColumn whole (interval.gap q) :=
    orientRight_ofColumn_ofTail whole valid e traversal _ _ rfl
  have survives (q : Gap long) (qm : q ∈ chain.part child) :
      r.marks.length + 1 ≤ q.val := by
    have below := ((component q).mp qm).2.1
    let full := Segment.ofColumn whole q
    have mem : full.run ∈ tail := (List.mem_cons.mp full.runMem).resolve_left (fun eq => by
      have same : full.height = root.height := congrArg Run.height (eq.trans run.symm)
      have rootNonzero := Nat.zero_lt_of_lt nonroot
      change full.height ≤ root.height - 1 at below
      omega)
    exact (column_run_mem_tail_iff whole nonempty q).mp mem
  have pm : p ∈ chain.part child := (component p).mpr (ConnectedBelow.refl (Nat.le_pred_of_lt nonroot))
  let rep : Gap short := ⟨p.val - (r.marks.length + 1), by
    have bound : p.val < long.length + 1 := p.isLt
    have past := survives p pm
    omega⟩
  have pAt : interval.gap rep = p := Fin.ext (Nat.add_sub_of_le (survives p pm))
  let subFirst := tunnelPhase first long.get (interval.gap 0)
  obtain ⟨subBlocks, top⟩ := exists_blocks subFirst ord inj stations drawnShort
  let index := subBlocks.index rep
  have castTop {rs ts : List Run} (eq : rs = ts) (good : check rs = true) (a b : Segment rs) :
      topComponent good a = topComponent good b ↔
        topComponent (eq ▸ good) (cast (congrArg Segment eq) a) =
        topComponent (eq ▸ good) (cast (congrArg Segment eq) b) := by cases eq; rfl
  have members (q : Gap short) : q ∈ subBlocks.columns index ↔ interval.gap q ∈ chain.part child := by
    rw [subBlocks.mem_columns, top, castTop drawing, newGap, newGap]
    have atShort (u : Gap short) : e (shortSeg u) = Segment.ofColumn valid u := e.apply_symm_apply _
    rw [← atShort rep, ← atShort q]
    have underRep : (shortSeg rep).ofTail.Within root := by rwa [atOld rep, pAt]
    rw [topComponent_suffix_eq_iff_connected_below_root whole valid e heights overlap run (firstTop root run) underRep,
      atOld rep, atOld q, pAt]
    exact (component _).symm
  have image : (subBlocks.columns index).map interval.gapEmbedding = chain.part child := by
    ext q
    constructor
    · intro mem
      obtain ⟨u, um, rfl⟩ := Finset.mem_map.mp mem
      exact (members u).mp um
    · intro mem
      let u : Gap short := ⟨q.val - (r.marks.length + 1), by
        have bound : q.val < long.length + 1 := q.isLt
        have past := survives q mem
        omega⟩
      have eq : interval.gap u = q := Fin.ext (Nat.add_sub_of_le (survives q mem))
      exact Finset.mem_map.mpr ⟨u, (members u).mpr (eq.symm ▸ mem), eq⟩
  have castHeight {rs ts : List Run} (eq : rs = ts) (s : Segment rs) :
      (cast (congrArg Segment eq) s).height = s.height := by cases eq; rfl
  have castOverlap {rs ts : List Run} (eq : rs = ts) (s t : Segment rs) :
      (cast (congrArg Segment eq) s).Overlaps (cast (congrArg Segment eq) t) ↔ s.Overlaps t := by cases eq; rfl
  have levels (q : Gap short) : height (gapRun long (interval.gap q)) = hs (gapRun short q) := by
    have longHeight := (gapSegment_height order injective (interval.gap q)).symm
    have shortHeight := gapSegment_height ord inj q
    have comparison : (Segment.ofColumn whole (interval.gap q)).height = (Segment.ofColumn valid q).height := by
      have h := heights (shortSeg q)
      change (e (e.symm (Segment.ofColumn valid q))).height = (shortSeg q).height at h
      rw [Equiv.apply_symm_apply] at h
      exact (congrArg Segment.height (atOld q)).symm.trans h.symm
    exact longHeight.trans ((castHeight drawn _).symm.trans
      ((congrArg Segment.height (oldGap _)).trans (comparison.trans
        ((congrArg Segment.height (newGap _)).symm.trans ((castHeight drawing _).trans shortHeight)))))
  have overlaps (q t : Gap short) : GapOverlap x (interval.gap q) (interval.gap t) → GapOverlap xs q t := by
    change (gapSegment order injective (interval.gap q)).Overlaps (gapSegment order injective (interval.gap t)) →
      (gapSegment ord inj q).Overlaps (gapSegment ord inj t)
    rw [← castOverlap drawn, ← castOverlap drawing, oldGap, oldGap, newGap, newGap, ← atOld q, ← atOld t]
    intro ov
    have same := (overlap (shortSeg q) (shortSeg t)).mpr ov
    simpa only [shortSeg, Equiv.apply_symm_apply] using same
  have suffixOrders : CheckedComponentOrders short := wordEq.symm ▸ shorter
  obtain ⟨result, outer, _⟩ := suffixOrders subFirst xs hs ord inj stations drawnShort subBlocks top index
  apply chain.exists_child_order_from_interval interval rfl letters image overlaps levels result
  intro u um j incident outside
  have ends : u.val = 0 ∧ j.val = r.marks.length := by
    have bound := u.isLt
    change j.val < r.marks.length + 1 ∨ r.marks.length + 1 + short.length ≤ j.val at outside
    have fullBound : j.val < long.length := j.isLt
    rcases incident with left | right
    · have eq := congrArg Fin.val left
      change r.marks.length + 1 + u.val = j.val at eq
      omega
    · have eq := congrArg Fin.val right
      change r.marks.length + 1 + u.val = j.val + 1 at eq
      omega
  have front : (interval.gap u).val = r.marks.length + 1 := by
    change r.marks.length + 1 + u.val = r.marks.length + 1
    omega
  rcases attached (interval.gap u) ((members u).mp um) front with maximum | free
  · left
    intro v vm ne
    have ht (q : Gap short) (qm : q ∈ subBlocks.columns index) (different : q ≠ u) :
        (gapSegment ord inj q).height < (gapSegment ord inj u).height := by
      simp only [Segment.height, gapSegment_height]
      rw [← levels q, ← levels u]
      exact maximum _ ((members q).mp qm) (fun same => different (interval.gapEmbedding.injective same))
    have topU : (gapSegment ord inj u).IsTop := by
      have root := subBlocks.highest_gap_eq_top_root drawnShort top um (by
        intro q qm different
        simpa only [Segment.height, gapSegment_height] using ht q qm different)
      exact root.symm ▸ (topComponent drawnShort (gapSegment ord inj u)).property
    exact outer vm um ne topU
  · exact Or.inr (fun k km eq => free k km (eq.trans (congrArg (· % 2) ends.2)))

end MapFolding.ComponentAssembly

namespace MapFolding.ComponentAssembly

open GluingCandidate RayDiagram RayDiagram.Segment RayFaceAccounting StackAssembly TunnelInsertion

/-- The children of a maximal first run inherit their
orders from its shorter suffix when the attaching port is highest
or its child retains no links on the attaching side. -/
theorem CeilingSideChain.exists_child_orders_of_maximal_first_run
    {r : Run} {tail : List Run} {first : Bool}
    {x : WordPoint (RayDiagram.word (r :: tail)) → Nat}
    {height : RunIndex (RayDiagram.word (r :: tail)) → Nat}
    {g : Gap (RayDiagram.word (r :: tail))}
    {cut : CeilingCut x g} {b : Bool} {n : Nat}
    {order : WordDrawingOrder x height} {injective : Function.Injective height}
    (chain : CeilingSideChain order injective cut b n)
    (stations : ∀ {s t}, IsStation (RayDiagram.word (r :: tail)) s → x s = x t → s = t)
    (checked : check (drawWord x height) = true)
    (drawn : drawWord x height = r :: tail)
    (whole : check (r :: tail) = true) (nonempty : tail ≠ [])
    (run : (Segment.ofColumn whole g).run = r) (firstTop : ∀ s : Segment (r :: tail), s.run = r → s.IsTop)
    (phase : Nat) (alternates : ∀ k : Fin n, (chain.ray k).val.val % 2 = (phase + k.val) % 2)
    (attached : ∀ k p, chain.Owns k p → p.val = r.marks.length + 1 →
      (∀ q, chain.Owns k q → q ≠ p → height (gapRun _ q) < height (gapRun _ p)) ∨
      (∀ j : Fin (RayDiagram.word (r :: tail)).length, chain.Owns k j.castSucc → chain.Owns k j.succ →
        j.val % 2 ≠ r.marks.length % 2))
    (shorter : CheckedComponentOrders (RayDiagram.word tail)) :
    Nonempty (∀ k, (chain.partition first phase stations checked alternates).ChildOrder height k) := by
  suffices localOrders : ∀ k : Fin (n + 1),
      Nonempty ((chain.partition first phase stations checked alternates).ChildOrder height k) from
    ⟨fun k => Classical.choice (localOrders k)⟩
  intro k
  let lower := (chain.component k).lower
  have own (q : Gap (RayDiagram.word (r :: tail))) :
      q ∈ (chain.partition first phase stations checked alternates).part k ↔ chain.Owns k q :=
    chain.mem_partition_part first phase stations checked alternates
  have under : lower.val.ofBelowHeight.Within (gapSegment order injective g) := by
    obtain ⟨p, pAt⟩ := (gapSegment_bijective order injective).2 lower.val.ofBelowHeight
    have pm : p ∈ chain.columns := chain.mem_columns.mpr ⟨k, by
      change (gapSegment order injective p).Within lower.val.ofBelowHeight
      rw [pAt]
      exact Within.refl _⟩
    exact pAt ▸ ((chain.mem_columns_iff_within_side checked).mp pm).2.1
  let partition := chain.partition first phase stations checked alternates
  obtain ⟨p, underRoof, low, component⟩ := partition.lower_component_columns k drawn whole lower under own
  refine partition.exists_child_order_of_maximal_first_run order injective drawn whole nonempty
    (Segment.ofColumn whole g) run firstTop p underRoof low component ?_ shorter
  intro p pm last
  rcases attached k p ((own p).mp pm) last with highest | free
  · exact Or.inl (fun q qm ne => highest q ((own q).mp qm) ne)
  · exact Or.inr (fun j kept => free j ((own _).mp kept.1) ((own _).mp kept.2))

/-- An uncovered ceiling on a maximal first run whose lower chain can be reattached
once each child has been ordered in the shorter suffix. -/
structure Blocks.FirstRunSuffixCeiling {word : List Junction} {x : WordPoint word → Nat}
    {first : Bool} (blocks : Blocks first x) {height : RunIndex word → Nat}
    (i : Fin (blocks.boundaries + 1)) (order : WordDrawingOrder x height)
    (injective : Function.Injective height) where
  ceiling : Gap word
  cut : CeilingCut x ceiling
  member : ceiling ∈ blocks.columns i
  highest : ∀ p ∈ blocks.columns i, p ≠ ceiling → height (gapRun word p) < height (gapRun word ceiling)
  head : Run
  suffixRuns : List Run
  drawing : drawWord x height = head :: suffixRuns
  nonempty : suffixRuns ≠ []
  maximalHead : ∀ s : Segment (head :: suffixRuns), s.run = head → s.IsTop
  atRun : (gapSegment order injective ceiling).run = head
  contacts : Nat
  phase : Nat
  chain : CeilingSideChain order injective cut (!goingRight word ceiling.val) contacts
  alternates : ∀ k : Fin contacts, (chain.ray k).val.val % 2 = (phase + k.val) % 2
  ends : cut.EndPorts chain blocks i phase
  attached : ∀ k p, chain.Owns k p → p.val = head.marks.length + 1 →
    (∀ q, chain.Owns k q → q ≠ p → height (gapRun word q) < height (gapRun word p)) ∨
    (∀ j : Fin word.length, chain.Owns k j.castSucc → chain.Owns k j.succ →
      j.val % 2 ≠ head.marks.length % 2)
  compatible : cut.PortsCompatible blocks i height
  opposite : ∀ {j k : Fin word.length},
    blocks.index j.castSucc ≠ blocks.index j.succ → blocks.index k.castSucc ≠ blocks.index k.succ →
    blocks.index (rightTunnelColumn word j) = i → blocks.index (leftTunnelColumn word k) = i →
    j.val % 2 ≠ k.val % 2

/-- A first-run ceiling ending at the attaching turn admits a suffix
certificate from spanning interior children, an outer child with no cuts,
and aligned exterior interfaces. -/
theorem Blocks.exists_first_run_certificate_of_cut_free_end
    {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
    {first : Bool} (blocks : Blocks first x) {i : Fin (blocks.boundaries + 1)}
    {order : WordDrawingOrder x height} {injective : Function.Injective height}
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true)
    (top : ∀ a b : Gap word, blocks.index a = blocks.index b ↔
      topComponent checked (gapSegment order injective a) = topComponent checked (gapSegment order injective b))
    {head : Run} {tail : List Run} (drawing : drawWord x height = head :: tail)
    (nonempty : tail ≠ [])
    (maximalHead : ∀ s : Segment (head :: tail), s.run = head → s.IsTop)
    {g : Gap word} (atRun : (gapSegment order injective g).run = head)
    (finish : g.val = head.marks.length)
    (cut : CeilingCut x g) (gm : g ∈ blocks.columns i)
    (highest : ∀ p ∈ blocks.columns i, p ≠ g → height (gapRun word p) < height (gapRun word g))
    {n : Nat} (chain : CeilingSideChain order injective cut (!goingRight word g.val) n)
    (spans : ∀ k : Fin (n + 1), 0 < k.val → k.val < n → ∃ p : Gap word,
      x (gapLeft word p) = (chain.component k).spanLeft ∧
        x (gapRight word p) = (chain.component k).spanRight)
    (outerCutFree : ∀ j : Fin word.length,
      let k : Fin (n + 1) := if !goingRight word g.val then 0 else Fin.last n
      ¬ (chain.Owns k j.castSucc ∧ chain.Owns k j.succ))
    (leftInterface : ∀ {j : Fin word.length}, blocks.index j.castSucc ≠ blocks.index j.succ →
      blocks.index (rightTunnelColumn word j) = i → x (gapLeft word g) = x (markerPoint j))
    (rightInterface : ∀ {j : Fin word.length}, blocks.index j.castSucc ≠ blocks.index j.succ →
      blocks.index (leftTunnelColumn word j) = i → x (gapRight word g) = x (markerPoint j)) :
    ∃ shape : blocks.FirstRunSuffixCeiling i order injective, shape.suffixRuns = tail := by
  obtain ⟨phase, alternates, ends⟩ := blocks.phase_and_end_ports order injective stations checked top cut gm highest
    chain spans outerCutFree leftInterface rightInterface
  refine ⟨⟨g, cut, gm, highest, head, tail, drawing, nonempty, maximalHead, atRun, n, phase, chain,
    alternates, ends, ?_, cut.portsCompatible_of_aligned_interfaces order injective stations checked
      highest leftInterface rightInterface, ?_⟩, rfl⟩
  · intro k p own atSuffix
    right
    let j : Fin word.length := ⟨head.marks.length, by have := p.isLt; omega⟩
    have jp : p = j.succ := Fin.ext atSuffix
    have jg : g = j.castSucc := Fin.ext finish
    have cm := chain.mem_columns.mpr ⟨k, own⟩
    have pm := chain.columns_eq_sideColumns cut checked top gm highest ▸ cm
    have ending := ends j pm (Or.inr jp) (Or.inl (Or.inl jg))
    let outer : Fin (n + 1) := if !goingRight word g.val then 0 else Fin.last n
    have outerOwn : chain.Owns outer p := by
      change (if !goingRight word g.val then _ else _) at ending
      split at ending <;> rename_i dir
      all_goals simpa only [outer, dir, Bool.false_eq_true, ↓reduceIte] using ending.1
    have atOuter := ((chain.index_eq_iff_owns checked cm).mpr own).symm.trans
      ((chain.index_eq_iff_owns checked cm).mpr outerOwn)
    subst k
    intro l lm rm _
    exact outerCutFree l ⟨lm, rm⟩
  · intro j k jCross kCross enters exits
    exact Blocks.opposite_sides_of_spanning_gap order injective stations checked
      (leftInterface jCross enters) (rightInterface kCross exits)

/-- An uncovered first-run ceiling inherits the lower chain from the
suffix. The half on the other side of the empty cut has no lower gaps. -/
theorem Blocks.hasCheckedComponentOrder_of_first_run_suffix_orders
    {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
    {first : Bool} (blocks : Blocks first x) {i : Fin (blocks.boundaries + 1)}
    {order : WordDrawingOrder x height} {injective : Function.Injective height}
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true)
    (top : ∀ a b : Gap word, blocks.index a = blocks.index b ↔
      topComponent checked (gapSegment order injective a) = topComponent checked (gapSegment order injective b))
    (shape : blocks.FirstRunSuffixCeiling i order injective)
    (shorter : CheckedComponentOrders (RayDiagram.word shape.suffixRuns)) :
    blocks.HasCheckedComponentOrder order injective i := by
  obtain ⟨g, cut, gm, highest, r, tail, drawn, nonempty, firstTop, atRun,
    n, phase, chain, alternates, ends, attached, compatible, opposite⟩ := shape
  have read := (word_drawWord_of_order order).symm.trans (congrArg RayDiagram.word drawn)
  subst word
  let word := RayDiagram.word (r :: tail)
  have whole : check (r :: tail) = true := drawn ▸ checked
  have castGap (q : Gap word) : cast (congrArg Segment drawn) (gapSegment order injective q) =
      Segment.ofColumn whole q := by
    rw [CeilingCut.cast_gapSegment_eq_ofColumn order injective whole drawn q]
    congr 1
  have transport {rs ts : List Run} (eq : rs = ts) (s : Segment rs) :
      (cast (congrArg Segment eq) s).run = s.run := by cases eq; rfl
  have headRun : (Segment.ofColumn whole g).run = r :=
    (congrArg Segment.run (castGap g)).symm.trans ((transport drawn _).trans atRun)
  obtain ⟨children⟩ := chain.exists_child_orders_of_maximal_first_run stations checked
    drawn whole nonempty headRun firstTop phase alternates attached shorter
  have removed : r ∉ tail := by
    have nd := heights_nodup_of_check whole
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at nd
    exact fun mem => nd.1 ⟨r, mem, rfl⟩
  have gBefore : g.val < r.marks.length + 1 := by
    by_contra! past
    exact removed (headRun ▸ (column_run_mem_tail_iff whole nonempty g).mpr past)
  have retained (p : Gap word) (pm : p ∈ blocks.columns i) (ne : p ≠ g) :
      r.marks.length + 1 ≤ p.val := by
    apply (column_run_mem_tail_iff whole nonempty p).mp
    apply (List.mem_cons.mp (Segment.ofColumn whole p).runMem).resolve_left
    intro eq
    have atR : (gapSegment order injective p).run = r :=
      (transport drawn _).symm.trans ((congrArg Segment.run (castGap p)).trans eq)
    have same := congrArg Run.height (atR.trans atRun.symm)
    rw [gapSegment_height, gapSegment_height] at same
    exact (highest p pm ne).ne same
  let b := !goingRight word g.val
  have oneSide : Nonempty (CeilingCut.SideWallOrder blocks g height (cut.sideColumns blocks i b)) :=
    cut.exists_side_wall_order_of_chain checked stations top gm highest phase chain alternates children ends
  have emptySide {t : Bool} (ne : t ≠ (!goingRight word g.val)) : cut.sideColumns blocks i t = ∅ := by
    apply Finset.not_nonempty_iff_eq_empty.mp
    rintro ⟨p, pm⟩
    have eq : t = goingRight word g.val := by
      cases t <;> cases dir : goingRight word g.val <;> simp_all
    have location := cut.side_columns_before_after order pm
    change (if t == goingRight word g.val then p.val < g.val else g.val < p.val) at location
    have before : p.val < g.val := by simpa only [eq, beq_self_eq_true, ite_true] using location
    obtain ⟨inBlock, different, _⟩ := cut.mem_sideColumns.mp pm
    exact (before.trans gBefore).not_ge (retained p inBlock different)
  have side (t : Bool) : Nonempty (CeilingCut.SideWallOrder blocks g height (cut.sideColumns blocks i t)) := by
    by_cases present : t = b
    · exact present.symm ▸ oneSide
    · exact ⟨CeilingCut.SideWallOrder.of_empty (emptySide present)⟩
  let sides (t : Bool) := Classical.choice (side t)
  obtain ⟨result, _, enclosed⟩ := cut.exists_local_wall_order_preserving_sides order gm highest
    (fun t => (sides t).order) (fun t => (sides t).nested) (fun t => (sides t).free) compatible
  exact blocks.hasCheckedComponentOrder_of_outermost top gm (fun {_} => highest _) result enclosed opposite

/-- Move the child orders of a covered first-run ceiling from
the oriented suffix back to their original columns. -/
theorem _root_.MapFolding.RayFaceAccounting.CoveredCeilingChain.exists_child_orders_of_maximal_first_run
    {r : Run} {tail : List Run} {first : Bool}
    {x : WordPoint (RayDiagram.word (r :: tail)) → Nat}
    {height : RunIndex (RayDiagram.word (r :: tail)) → Nat}
    {g : Gap (RayDiagram.word (r :: tail))} {n : Nat}
    {order : WordDrawingOrder x height} {injective : Function.Injective height}
    (chain : CoveredCeilingChain order injective g n)
    (stations : ∀ {s t}, IsStation (RayDiagram.word (r :: tail)) s → x s = x t → s = t)
    (checked : check (drawWord x height) = true)
    (drawn : drawWord x height = r :: tail)
    (whole : check (r :: tail) = true) (nonempty : tail ≠ [])
    (run : (Segment.ofColumn whole g).run = r)
    (firstTop : ∀ s : Segment (r :: tail), s.run = r → s.IsTop)
    (opposite : ∀ j k : Fin n, j.val + 1 = k.val → (chain.ray j).val.val % 2 ≠ (chain.ray k).val.val % 2)
    (attached : ∀ k p, chain.Owns k p → p.val = r.marks.length + 1 →
      (∀ q, chain.Owns k q → q ≠ p → height (gapRun _ q) < height (gapRun _ p)) ∨
      (∀ j : Fin (RayDiagram.word (r :: tail)).length, chain.Owns k j.castSucc → chain.Owns k j.succ →
        j.val % 2 ≠ r.marks.length % 2))
    (shorter : CheckedComponentOrders (RayDiagram.word tail)) :
    Nonempty (∀ k, (chain.partition first stations checked opposite).ChildOrder height k) := by
  let partition := chain.partition first stations checked opposite
  suffices localOrders : ∀ k : Fin (n + 1), Nonempty (partition.ChildOrder height k) from
    ⟨fun k => Classical.choice (localOrders k)⟩
  intro k
  let lower := (chain.component k).val
  have own (q : Gap (RayDiagram.word (r :: tail))) : q ∈ partition.part k ↔ chain.Owns k q :=
    chain.mem_partition_part stations checked opposite
  have under : lower.val.ofBelowHeight.Within (gapSegment order injective g) := by
    obtain ⟨p, atP⟩ := (gapSegment_bijective order injective).2 lower.val.ofBelowHeight
    have pm : p ∈ chain.lowerColumns := chain.mem_lowerColumns.mpr ⟨k, by
      change (gapSegment order injective p).Within lower.val.ofBelowHeight
      rw [atP]
      exact Within.refl _⟩
    exact atP ▸ ((chain.mem_lowerColumns_iff_within checked).mp pm).2
  obtain ⟨p, underRoof, low, component⟩ := partition.lower_component_columns k drawn whole lower under own
  refine partition.exists_child_order_of_maximal_first_run order injective drawn whole nonempty
    (Segment.ofColumn whole g) run firstTop p underRoof low component ?_ shorter
  intro p pm atSuffix
  rcases attached k p ((own p).mp pm) atSuffix with highest | free
  · exact Or.inl (fun q qm ne => highest q ((own q).mp qm) ne)
  · exact Or.inr (fun j kept => free j ((own _).mp kept.1) ((own _).mp kept.2))

/-- A covered ceiling on a maximal first run, with the port conditions
needed to reassemble it after folding the suffix. -/
structure Blocks.CoveredFirstRunSuffixCeiling {word : List Junction} {x : WordPoint word → Nat}
    {first : Bool} (blocks : Blocks first x) {height : RunIndex word → Nat}
    (i : Fin (blocks.boundaries + 1)) (order : WordDrawingOrder x height)
    (injective : Function.Injective height) where
  ceiling : Gap word
  head : Run
  suffixRuns : List Run
  drawing : drawWord x height = head :: suffixRuns
  nonempty : suffixRuns ≠ []
  maximalHead : ∀ s : Segment (head :: suffixRuns), s.run = head → s.IsTop
  atRun : (gapSegment order injective ceiling).run = head
  contacts : Nat
  chain : CoveredCeilingChain order injective ceiling contacts
  covered : GapCovered x height ceiling
  columns : blocks.columns i = insert ceiling chain.lowerColumns
  opposite : ∀ j k : Fin contacts, j.val + 1 = k.val →
    (chain.ray j).val.val % 2 ≠ (chain.ray k).val.val % 2
  turns : ∀ j, IncidentCut chain.lowerColumns ceiling j → 0 < contacts →
    (x (markerPoint j) = x (gapLeft word ceiling) →
      x (gapRight word (portColumn ceiling j)) = (chain.component 0).val.val.spanRight) ∧
    (x (markerPoint j) = x (gapRight word ceiling) →
      x (gapLeft word (portColumn ceiling j)) = (chain.component (Fin.last contacts)).val.val.spanLeft)
  exterior : blocks.LowerPortsSpan chain i
  attached : ∀ k p, chain.Owns k p → p.val = head.marks.length + 1 →
    (∀ q, chain.Owns k q → q ≠ p → height (gapRun word q) < height (gapRun word p)) ∨
    (∀ j : Fin word.length, chain.Owns k j.castSucc → chain.Owns k j.succ →
      j.val % 2 ≠ head.marks.length % 2)

/-- Cut-free end children supply the attaching walls of a covered
first-run ceiling. Spanning interior gaps fix the two sides of each
interior child, even when that child retains ray links. -/
theorem Blocks.exists_covered_first_run_certificate_of_cut_free_ends
    {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
    {first : Bool} (blocks : Blocks first x) {i : Fin (blocks.boundaries + 1)} {g : Gap word}
    {order : WordDrawingOrder x height} {injective : Function.Injective height}
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true)
    (top : ∀ a b : Gap word, blocks.index a = blocks.index b ↔
      topComponent checked (gapSegment order injective a) = topComponent checked (gapSegment order injective b))
    {head : Run} {tail : List Run} (drawing : drawWord x height = head :: tail) (nonempty : tail ≠ [])
    (maximalHead : ∀ s : Segment (head :: tail), s.run = head → s.IsTop)
    (atRun : (gapSegment order injective g).run = head)
    (atFinish : g.val = head.marks.length)
    (gm : g ∈ blocks.columns i)
    (highest : ∀ {p}, p ∈ blocks.columns i → p ≠ g →
      height (gapRun word p) < height (gapRun word g))
    {n : Nat} (chain : CoveredCeilingChain order injective g n)
    (covered : GapCovered x height g) (contacts : 0 < n)
    (interior : ∀ k : Fin (n + 1), 0 < k.val → k.val < n → ∃ p, chain.Spans k p)
    (noEndCuts : ∀ k : Fin (n + 1), (k = 0 ∨ k = Fin.last n) →
      ∀ j : Fin word.length, ¬ (chain.Owns k j.castSucc ∧ chain.Owns k j.succ))
    (turnPorts : ∀ j, IncidentCut chain.lowerColumns g j →
      portColumn g j ≠ 0 ∧ portColumn g j ≠ Fin.last word.length)
    (exterior : blocks.LowerPortsNonterminal chain i) :
    ∃ shape : blocks.CoveredFirstRunSuffixCeiling i order injective, shape.suffixRuns = tail := by
  have columns := blocks.columns_eq_insert_lowerColumns chain checked top gm (fun {_} => highest)
  have opposite := chain.opposite_contacts_of_spanning_children stations checked (by
    intro j k next
    have bound : j.succ.val < n := by change j.val + 1 < n; rw [next]; exact k.isLt
    obtain ⟨p, _, lo, hi⟩ := interior j.succ (Nat.succ_pos j.val) bound
    exact ⟨p, lo, hi⟩)
  refine ⟨⟨g, head, tail, drawing, nonempty, maximalHead, atRun, n, chain, covered, columns,
    opposite, ?_, blocks.lowerPortsSpan_of_no_retained_end_cuts chain stations checked columns
      contacts noEndCuts exterior, ?_⟩, rfl⟩
  · intro j incident pos
    obtain ⟨start, finish⟩ := turnPorts j incident
    exact chain.nonterminal_turn_port_reaches_contact_of_no_end_cuts stations checked noEndCuts
      incident pos start finish
  · intro k p own atSuffix
    let j : Fin word.length := ⟨head.marks.length, by have := p.isLt; omega⟩
    have left : j.castSucc = g := Fin.ext atFinish.symm
    have right : j.succ = p := Fin.ext atSuffix.symm
    have incident : IncidentCut chain.lowerColumns g j :=
      Or.inl ⟨left, right.symm ▸ chain.mem_lowerColumns.mpr ⟨k, own⟩⟩
    have atPort : portColumn g j = p := by rw [portColumn, ite_eq_left left, right]
    have endChild := chain.incident_turn_port_at_end stations checked incident
    have atEnd : k = 0 ∨ k = Fin.last n := endChild.imp
      (fun h => chain.owns_unique checked own (atPort ▸ h.1))
      (fun h => chain.owns_unique checked own (atPort ▸ h.1))
    exact Or.inr (fun j left right => (noEndCuts k atEnd j ⟨left, right⟩).elim)

/-- The covered ceiling of a maximal first run inherits child orders
from the checked suffix and uses its own balance to join them. -/
theorem Blocks.hasCheckedComponentOrder_of_covered_first_run_suffix_orders
    {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
    {first : Bool} (blocks : Blocks first x) {i : Fin (blocks.boundaries + 1)}
    {order : WordDrawingOrder x height} {injective : Function.Injective height}
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true)
    (top : ∀ a b : Gap word, blocks.index a = blocks.index b ↔
      topComponent checked (gapSegment order injective a) = topComponent checked (gapSegment order injective b))
    (shape : blocks.CoveredFirstRunSuffixCeiling i order injective)
    (shorter : CheckedComponentOrders (RayDiagram.word shape.suffixRuns)) :
    blocks.HasCheckedComponentOrder order injective i := by
  obtain ⟨g, r, tail, drawn, nonempty, firstTop, atRun, n, chain, covered, columns,
    opposite, turns, exterior, attached⟩ := shape
  have read := (word_drawWord_of_order order).symm.trans (congrArg RayDiagram.word drawn)
  subst word
  have whole : check (r :: tail) = true := drawn ▸ checked
  have correspondence : cast (congrArg Segment drawn) (gapSegment order injective g) = Segment.ofColumn whole g := by
    rw [CeilingCut.cast_gapSegment_eq_ofColumn order injective whole drawn g]
    congr 1
  have preserves {rs ts : List Run} (eq : rs = ts) (s : Segment rs) :
      (cast (congrArg Segment eq) s).run = s.run := by cases eq; rfl
  have firstRun : (Segment.ofColumn whole g).run = r :=
    (congrArg Segment.run correspondence).symm.trans ((preserves drawn _).trans atRun)
  obtain ⟨children⟩ := chain.exists_child_orders_of_maximal_first_run stations checked drawn whole
    nonempty firstRun firstTop opposite attached shorter
  exact blocks.hasCheckedComponentOrder_of_spanning_covered_ceiling top
    ⟨g, n, chain, covered, columns, opposite, turns, exterior, children⟩

end MapFolding.ComponentAssembly

namespace MapFolding.ComponentAssembly

open GluingCandidate RayDiagram RayDiagram.Segment RayFaceAccounting

/-- A covered gap before the last marker of a maximal first run uses
the orders of the shorter suffix. The first run's outgoing turn
attaches to a different component. -/
theorem Blocks.hasCheckedComponentOrder_of_covered_earlier_gap_on_maximal_first_run
    {r : Run} {tail : List Run} {first : Bool}
    {x : WordPoint (RayDiagram.word (r :: tail)) → Nat}
    {height : RunIndex (RayDiagram.word (r :: tail)) → Nat}
    (blocks : Blocks first x) {i : Fin (blocks.boundaries + 1)}
    {order : WordDrawingOrder x height} {injective : Function.Injective height}
    (stations : ∀ {s t}, IsStation (RayDiagram.word (r :: tail)) s → x s = x t → s = t)
    (checked : check (drawWord x height) = true)
    (top : ∀ a b : Gap (RayDiagram.word (r :: tail)), blocks.index a = blocks.index b ↔
      topComponent checked (gapSegment order injective a) = topComponent checked (gapSegment order injective b))
    (drawing : drawWord x height = r :: tail) (nonempty : tail ≠ [])
    {g : Gap (RayDiagram.word (r :: tail))}
    {m : Nat} (chain : CoveredCeilingChain order injective g m)
    (covered : GapCovered x height g)
    (gm : g ∈ blocks.columns i)
    (maximal : ∀ s : Segment (r :: tail), s.run = r → s.IsTop)
    (atRun : (gapSegment order injective g).run = r)
    (early : g.val < r.marks.length)
    (smaller : CheckedComponentOrders (RayDiagram.word tail)) :
    blocks.HasCheckedComponentOrder order injective i := by
  let word := RayDiagram.word (r :: tail)
  let seg := gapSegment order injective
  have whole : check (r :: tail) = true := drawing ▸ checked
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
  obtain ⟨s,rest,rfl⟩ := List.exists_cons_of_ne_nil nonempty
  let labels := r.marks.map (fun m => if m.2 = RayMatching.Ray.north then Junction.north else Junction.south)
  let turn := if s.height < r.height then Junction.east else Junction.west
  have read : word = labels ++ turn :: RayDiagram.word (s :: rest) := by
    simp [word,labels,turn,RayDiagram.word,List.append_assoc]
  have length : labels.length = r.marks.length := List.length_map _
  let turnCut : Fin word.length := ⟨r.marks.length,by
    rw [read,List.length_append,length,List.length_cons]
    omega⟩
  have firstRun (p : Gap word) (before : p.val ≤ r.marks.length) : gapRun word p = 0 := by
    have bound : p.val ≤ labels.length := before.trans_eq length.symm
    apply Fin.ext
    change runNumber word p.val = 0
    unfold runNumber
    have take := congrArg (List.take p.val) read
    rw [take,List.take_append_of_le_length bound]
    apply List.countP_eq_zero.mpr
    intro j mem
    obtain ⟨mark,_,rfl⟩ := List.mem_map.mp (List.mem_of_mem_take mem)
    split <;> decide
  have runFirst : (seg turnCut.castSucc).height = (seg g).height := by
    have eq := (firstRun turnCut.castSucc (by rfl)).trans (firstRun g early.le).symm
    simpa only [seg,Segment.height,gapSegment_height] using congrArg height eq
  have noAttaching (t : Fin (m + 1)) (p : Gap word) (own : chain.Owns t p)
      (after : p.val = r.marks.length + 1) : False := by
    have eq : p = turnCut.succ := Fin.ext after
    subst p
    have pm := chain.mem_lowerColumns.mpr ⟨t,own⟩
    have inBlock : turnCut.succ ∈ blocks.columns i := columns.symm ▸ Finset.mem_insert_of_mem pm
    have low := ((chain.mem_lowerColumns_iff_within checked).mp pm).1
    have turnKind : (word.get turnCut).switchWalls = false := by
      apply Bool.eq_false_iff.mpr
      intro ray
      have equal := congrArg height (ray_same_run turnCut ray)
      have same : (seg turnCut.castSucc).height = (seg turnCut.succ).height := by
        simpa only [seg,Segment.height,gapSegment_height] using equal
      exact low.ne (same.symm.trans runFirst)
    have atBlock := blocks.overlaps (RayStationStack.incident_gaps_overlap_of_turn order turnKind)
    have other := blocks.mem_columns.mpr ((blocks.mem_columns.mp inBlock).trans atBlock.symm)
    have distinct : turnCut.castSucc ≠ g := fun h => early.ne (congrArg Fin.val h).symm
    have lt := highest other distinct
    exact lt.ne (by simpa only [seg,Segment.height,gapSegment_height] using runFirst)
  have parity (t : Fin (m + 1)) : (chain.component t).val.val.ofBelowHeight.SpanSidesOpposite := by
    obtain ⟨q,atQ⟩ := (gapSegment_bijective order injective).2 (chain.component t).val.val.ofBelowHeight
    exact atQ ▸ spanSidesOpposite_of_check order injective checked q
  let opposite := chain.opposite_contacts_of_child_span_parity parity
  obtain ⟨children⟩ := chain.exists_child_orders_of_maximal_first_run (first := first) stations checked drawing whole
    (by simp) run maximal opposite (fun t p own after => (noAttaching t p own after).elim) smaller
  have rays (j : Fin word.length) (before : j.val < r.marks.length) :
      (word.get j).switchWalls = true := by
    have bound : j.val < labels.length := before.trans_eq length.symm
    have item := congrArg (fun w : List Junction => w[j.val]?) read
    change word[j.val]? = _ at item
    rw [List.getElem?_append_left bound] at item
    have mem := (List.getElem?_eq_getElem j.isLt).symm
    change some (word.get j) = word[j.val]? at mem
    obtain ⟨mark,_,eq⟩ := Option.map_eq_some_iff.mp (by
      simpa only [labels,List.getElem?_map] using item.symm.trans mem.symm)
    rw [← eq]
    split <;> rfl
  have noCut (j : Fin word.length) : ¬ TunnelInsertion.IncidentCut chain.lowerColumns g j := by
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

/-- A covered ceiling before the last marker of a maximal first run. -/
structure Blocks.CoveredEarlierGapOnMaximalFirstRun
    {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat} {first : Bool}
    (blocks : Blocks first x) (i : Fin (blocks.boundaries + 1))
    (order : WordDrawingOrder x height) (injective : Function.Injective height) where
  ceiling : Gap word
  member : ceiling ∈ blocks.columns i
  head : Run
  tail : List Run
  drawing : drawWord x height = head :: tail
  nonempty : tail ≠ []
  maximal : ∀ s : Segment (head :: tail), s.run = head → s.IsTop
  atRun : (gapSegment order injective ceiling).run = head
  earlier : ceiling.val < head.marks.length
  covered : GapCovered x height ceiling

theorem Blocks.CoveredEarlierGapOnMaximalFirstRun.assemble
    {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat} {first : Bool}
    {blocks : Blocks first x} {i : Fin (blocks.boundaries + 1)}
    {order : WordDrawingOrder x height} {injective : Function.Injective height}
    (shape : blocks.CoveredEarlierGapOnMaximalFirstRun i order injective)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true)
    (top : ∀ a b : Gap word, blocks.index a = blocks.index b ↔
      topComponent checked (gapSegment order injective a) = topComponent checked (gapSegment order injective b))
    (smaller : CheckedComponentOrders (RayDiagram.word shape.tail)) :
    blocks.HasCheckedComponentOrder order injective i := by
  obtain ⟨g,gm,head,tail,drawing,nonempty,maximal,atRun,early,covered⟩ := shape
  have read := (word_drawWord_of_order order).symm.trans (congrArg RayDiagram.word drawing)
  subst word
  obtain ⟨_,⟨chain⟩⟩ := exists_covered_ceiling_chain order injective stations checked covered
  exact blocks.hasCheckedComponentOrder_of_covered_earlier_gap_on_maximal_first_run stations checked top
    drawing nonempty chain covered gm maximal atRun early smaller

/-- In the component-order induction, a certified first-run ceiling
can use the strictly shorter suffix. -/
theorem checkedComponentOrders_of_remaining_after_first_run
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
        ¬ Nonempty (blocks.FirstRunSuffixCeiling i order injective) →
        ¬ Nonempty (blocks.CoveredFirstRunSuffixCeiling i order injective) →
        ¬ Nonempty (blocks.CoveredEarlierGapOnMaximalFirstRun i order injective) →
        blocks.HasCheckedComponentOrder order injective i) :
    ∀ word, CheckedComponentOrders word := by
  apply checkedComponentOrders_of_remaining_after_terminal_clipping
  intro word first x height order injective stations checked blocks top i
    turns single spanning aligned cutFree chain terminal finalRun coveredFinal nonterminal _leftPorts _coveredTerminal _uncoveredTerminal _retained smaller
  have suffixLength {head : Run} {tail : List Run} (drawn : drawWord x height = head :: tail)
      (nonempty : tail ≠ []) : (RayDiagram.word tail).length < word.length := by
    have read := (word_drawWord_of_order order).symm.trans (congrArg RayDiagram.word drawn)
    rw [congrArg List.length read, word_cons_initial_run, List.length_append,
      initialRunLetters_length _ nonempty]
    omega
  by_cases initial : Nonempty (blocks.FirstRunSuffixCeiling i order injective)
  · obtain ⟨shape⟩ := initial
    exact blocks.hasCheckedComponentOrder_of_first_run_suffix_orders stations checked top shape
      (smaller _ (suffixLength shape.drawing shape.nonempty))
  by_cases coveredInitial : Nonempty (blocks.CoveredFirstRunSuffixCeiling i order injective)
  · obtain ⟨shape⟩ := coveredInitial
    exact blocks.hasCheckedComponentOrder_of_covered_first_run_suffix_orders stations checked top shape
      (smaller _ (suffixLength shape.drawing shape.nonempty))
  by_cases coveredEarly : Nonempty (blocks.CoveredEarlierGapOnMaximalFirstRun i order injective)
  · obtain ⟨shape⟩ := coveredEarly
    exact shape.assemble stations checked top (smaller _ (suffixLength shape.drawing shape.nonempty))
  · exact remaining word first x height order injective stations checked blocks top i
      turns single spanning aligned cutFree chain terminal finalRun coveredFinal nonterminal initial coveredInitial coveredEarly

end MapFolding.ComponentAssembly
