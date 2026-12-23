import MapFolding.DoubleCapOrders

/-! Wall orders for the interior of an excursion across a separator. -/

namespace MapFolding.RayDiagram.Segment

/-- The first segment starts at the first run's starting point. -/
theorem ofTraversal_initial_endpoint (head : Run) (rest : List Run) :
    (ofTraversal (runs := head :: rest) (List.cons_ne_nil _ _) 0).traversalEndpoints.1 = head.start := by
  let ps := head.marks.map Prod.fst ++ [head.finish]
  obtain ⟨p, tail, shape⟩ : ∃ p tail, ps = p :: tail := by cases h : head.marks <;> simp [ps, h]
  have points : head.points = head.start :: p :: tail := congrArg (List.cons head.start) shape
  have read := traversalData_atColumn (runs := head :: rest) (List.cons_ne_nil _ _) 0
  change _[0]? = _ at read
  simp only [List.flatMap_cons, points, List.tail_cons, List.zip_cons_cons, List.map_cons,
    List.cons_append, List.getElem?_cons_zero] at read
  exact congrArg Prod.fst (Prod.mk.inj (Option.some.inj read)).2 |>.symm

/-- The last segment finishes at the last run's final point. -/
theorem ofTraversal_terminal_endpoint (pre : List Run) (last : Run) :
    (ofTraversal (runs := pre ++ [last]) (by simp) (Fin.last _)).traversalEndpoints.2 = last.finish := by
  let runs := pre ++ [last]
  let data (r : Run) := (r.points.zip r.points.tail).map (r.height, ·)
  let project (entry : Nat × Nat × Nat) := entry.2.2
  have nonempty : runs ≠ [] := by simp [runs]
  have length : (runs.flatMap data).length = (word runs).length + 1 := by
    rw [show runs.flatMap data = _ from (all_traversalData runs).symm, List.length_map, all_length nonempty]
  have pairRead := traversalData_atColumn (runs := runs) nonempty (Fin.last (word runs).length)
  change (runs.flatMap data)[(word runs).length]? = _ at pairRead
  let endSegment := ofTraversal nonempty (Fin.last (word runs).length)
  have finalRead : (runs.flatMap data).getLast? = some (endSegment.height, endSegment.traversalEndpoints) := by
    rw [List.getLast?_eq_getElem?, length, Nat.add_sub_cancel]
    exact pairRead
  have lastData : data last ≠ [] := by
    rw [← List.length_pos_iff]
    simp [data, List.length_zip, Run.points]
  have proj : (data last).map project = last.points.tail := by
    simp only [data, List.map_map, project, Function.comp_def]
    exact List.map_snd_zip (by rw [List.length_tail]; exact Nat.sub_le _ _)
  have atLast := congrArg (Option.map project) finalRead
  rw [show runs.flatMap data = pre.flatMap data ++ data last by
    simp only [runs, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil],
    List.getLast?_append_of_ne_nil _ lastData, ← List.getLast?_map, proj] at atLast
  change last.points.tail.getLast? = some _ at atLast
  have lastPoint : last.points.tail.getLast? = some last.finish := by
    apply List.getLast?_eq_some_iff.mpr
    exact ⟨last.marks.map Prod.fst, rfl⟩
  rw [lastPoint] at atLast
  exact (Option.some.inj atLast).symm

end MapFolding.RayDiagram.Segment

namespace MapFolding.RayDiagram

open ComponentAssembly GluingCandidate RayMatching

/-- Clipping an excursion on the right and staggering its lower
initial endpoint preserves the word and yields both exposed ports
from a compatible order on its capped word. -/
theorem orders_of_right_excursion_of_connections {pre middle post : List Run} {a b : Run} {line bound : Nat}
    (oldPath : RunConnections (pre ++ a :: (middle ++ b :: post)))
    (ordered : (pre ++ a :: (middle ++ b :: post)).all Run.wellOrdered = true)
    (bounded : ∀ r ∈ pre ++ a :: (middle ++ b :: post), r.right ≤ bound)
    (aCross : a.left < line ∧ line < a.right) (bCross : b.left < line ∧ line < b.right)
    (clip : slice (pre ++ a :: (middle ++ b :: post)) line bound =
      a.clipped line bound :: (middle ++ [b.clipped line bound]))
    (midRight : ∀ r ∈ middle, line < r.left)
    (sliceValid : RunConditions (slice (pre ++ a :: (middle ++ b :: post)) line bound))
    (fresh : line ∉ stationAbscissas (pre ++ a :: (middle ++ b :: post)))
    (goRight : a.forward = true) (returnLeft : b.forward = false) (rise : a.height < b.height)
    (capped : Bool)
    (orders : let core := word (slice (pre ++ a :: (middle ++ b :: post)) line bound)
      CompatibleDrawingOrders (if capped then .east :: (core ++ [.west]) else core))
    (first : Bool) :
    let inside := slice (pre ++ a :: (middle ++ b :: post)) line bound
    ∃ (nonempty : inside ≠ []) (out : TunnelWallOrder first (word inside).get),
      (capped = true → out.InitialPageExposed ∧ out.TerminalPageExposed) ∧ RespectsTraversalNesting out nonempty := by
  let full := pre ++ a :: (middle ++ b :: post)
  let head := a.clipped line bound
  let last := b.clipped line bound
  let clipped := head :: (middle ++ [last])
  change slice full line bound = clipped at clip
  have aMem : a ∈ full := List.mem_append_right _ List.mem_cons_self
  have bMem : b ∈ full := by simp [full]
  have midMem (r : Run) (mem : r ∈ middle) : r ∈ full := by simp [full, mem]
  have conditions : RunConditions clipped := clip ▸ sliceValid
  have aDir : a.start < a.finish := of_decide_eq_true goRight
  have bDir : b.finish ≤ b.start := Nat.le_of_not_gt (of_decide_eq_false returnLeft)
  have stagedHead : head = ⟨line, a.finish, a.height, a.marks.filter
      (fun m => line < m.1 && m.1 < bound)⟩ := by
    have endBound : a.finish ≤ bound := (le_max_right _ _).trans (bounded a aMem)
    simp only [head, Run.clipped, goRight, ↓reduceIte, max_eq_left aCross.1.le,
      Run.right, max_eq_right aDir.le, min_eq_right endBound]
  have stagedLast : last = ⟨b.start, line, b.height, b.marks.filter
      (fun m => line < m.1 && m.1 < bound)⟩ := by
    have startBound : b.start ≤ bound := (le_max_left _ _).trans (bounded b bMem)
    simp only [last, Run.clipped, returnLeft, Bool.false_eq_true, ↓reduceIte, max_eq_left bCross.1.le,
      Run.right, max_eq_left bDir, min_eq_right startBound]
  have hDir : head.forward = true := by
    rw [stagedHead]
    exact decide_eq_true (show line < a.finish by simpa [Run.right, max_eq_right aDir.le] using aCross.2)
  have lDir : last.forward = false := by
    rw [stagedLast]
    have past : line < b.start := by simpa [Run.right, max_eq_left bDir] using bCross.2
    exact decide_eq_false past.not_gt
  have pos : 0 < line := aCross.1.pos
  have keep (r : Run) (mem : r ∈ middle) : r.clipped line bound = r :=
    Run.clipped_eq_self_of_bounds (List.all_eq_true.mp ordered r (midMem r mem))
      ⟨(midRight r mem).le, bounded r (midMem r mem)⟩
  have mapClip : (a :: (middle ++ [b])).map (fun r => r.clipped line bound) = clipped := by
    simp only [List.map_cons, List.map_append, clipped, head, last]
    congr 2
    simpa only [show (fun r : Run => r) = id from rfl, List.map_id] using (List.map_congr_left (g := fun r => r) keep)
  have finishesSub : ((a :: middle).map Run.finish).Sublist (full.map Run.finish) := by
    apply List.Sublist.map
    rw [show full = pre ++ ((a :: middle) ++ b :: post) from rfl]
    exact (List.sublist_append_left _ _).trans (List.sublist_append_right _ _)
  have finishMem {x : Nat} (mem : x ∈ (a :: middle).map Run.finish) : x ∈ stationAbscissas full :=
    List.mem_append_right _ (finishesSub.subset mem)
  have finishList : clipped.map Run.finish = (a :: middle).map Run.finish ++ [line] := by
    simp [clipped, stagedHead, stagedLast]
  have ends : (clipped.map Run.finish).Nodup := by
    rw [finishList, List.nodup_append]
    refine ⟨oldPath.stations.sublist (finishesSub.trans (List.sublist_append_right _ _)), by simp, ?_⟩
    intro x mem y hy
    obtain rfl := List.mem_singleton.mp hy
    exact fun eq => fresh (finishMem (eq ▸ mem))
  have clear (r : Run) (mem : r ∈ clipped) (m : Mark) (mark : m ∈ r.marks) :
      m.1 ∉ clipped.map Run.finish := by
    obtain ⟨s, source, positive, rfl⟩ := mem_slice.mp (clip.symm ▸ mem)
    have keepMark : m ∈ s.marks ∧ line < m.1 ∧ m.1 < bound := by simpa using mark
    rw [finishList, List.mem_append, List.mem_singleton]
    exact fun h => h.elim
      (fun hm => oldPath.marks s source m keepMark.1 (finishMem hm))
      (fun eq => keepMark.2.1.ne eq.symm)
  have positive (r : Run) (mem : r ∈ a :: (middle ++ [b])) :
      max line r.left < min bound r.right := by
    rcases List.mem_cons.mp mem with rfl | rest
    · rw [max_eq_left aCross.1.le, min_eq_right (bounded _ aMem)]
      exact aCross.2
    · rcases List.mem_append.mp rest with mid | atEnd
      · rw [max_eq_right (midRight r mid).le, min_eq_right (bounded r (midMem r mid))]
        have ne := r.start_ne_finish (List.all_eq_true.mp ordered r (midMem r mid))
        unfold Run.left Run.right
        omega
      · obtain rfl := List.mem_singleton.mp atEnd
        rw [max_eq_left bCross.1.le, min_eq_right (bounded _ bMem)]
        exact bCross.2
  have edges (u v : Run) (edge : (u,v) ∈ clipped.zip clipped.tail) :
      joins clipped u v = true := by
    rw [← mapClip, ← List.map_tail, List.zip_map] at edge
    obtain ⟨⟨s,t⟩, pair, pairEq⟩ := List.mem_map.mp edge
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj pairEq
    have original : (s,t) ∈ full.zip full.tail := by
      rw [show full = pre ++ a :: (middle ++ b :: post) from rfl, zip_tail_at_crossing]
      apply List.mem_append_right
      rw [show a :: (middle ++ b :: post) = (a :: middle) ++ b :: post from rfl, zip_tail_at_crossing]
      exact List.mem_append_left _ pair
    have sMem := (List.of_mem_zip pair).1
    have tMem : t ∈ middle ++ [b] := (List.of_mem_zip pair).2
    have tStart : line ≤ t.start := by
      rcases List.mem_append.mp tMem with mid | atEnd
      · exact (midRight t mid).le.trans (min_le_left _ _)
      · obtain rfl := List.mem_singleton.mp atEnd
        exact (max_eq_left bDir : t.right = t.start) ▸ bCross.2.le
    have connected := oldPath.connectors s t original
    have joined := connected
    simp only [joins, Bool.and_eq_true, beq_iff_eq] at joined
    have same := joined.1.1
    rw [← clip]
    exact joins_slice_of_join connected (same ▸ tStart)
      ((le_max_right _ _).trans (bounded s (List.of_mem_zip original).1))
      (positive s sMem) (positive t (List.mem_cons_of_mem _ tMem))
  dsimp only
  rw [clip] at orders ⊢
  refine ⟨List.cons_ne_nil _ _, ?_⟩
  exact orders_of_left_return conditions hDir lDir (congrArg Run.start stagedHead)
    (congrArg Run.finish stagedLast) pos midRight (by simpa only [head, last, Run.clipped_height] using rise) ends clear edges capped orders first

theorem exposed_orders_of_right_excursion_of_connections {pre middle post : List Run} {a b : Run} {line bound : Nat}
    (oldPath : RunConnections (pre ++ a :: (middle ++ b :: post)))
    (ordered : (pre ++ a :: (middle ++ b :: post)).all Run.wellOrdered = true)
    (bounded : ∀ r ∈ pre ++ a :: (middle ++ b :: post), r.right ≤ bound)
    (aCross : a.left < line ∧ line < a.right) (bCross : b.left < line ∧ line < b.right)
    (clip : slice (pre ++ a :: (middle ++ b :: post)) line bound =
      a.clipped line bound :: (middle ++ [b.clipped line bound]))
    (midRight : ∀ r ∈ middle, line < r.left)
    (sliceValid : RunConditions (slice (pre ++ a :: (middle ++ b :: post)) line bound))
    (fresh : line ∉ stationAbscissas (pre ++ a :: (middle ++ b :: post)))
    (goRight : a.forward = true) (returnLeft : b.forward = false) (rise : a.height < b.height)
    (orders : CompatibleDrawingOrders
      (.east :: word (slice (pre ++ a :: (middle ++ b :: post)) line bound) ++ [.west]))
    (first : Bool) :
    let inside := slice (pre ++ a :: (middle ++ b :: post)) line bound
    ∃ (nonempty : inside ≠ []) (out : TunnelWallOrder first (word inside).get),
      out.InitialPageExposed ∧ out.TerminalPageExposed ∧ RespectsTraversalNesting out nonempty := by
  obtain ⟨nonempty, out, exposed, nested⟩ := orders_of_right_excursion_of_connections oldPath ordered
    bounded aCross bCross clip midRight sliceValid fresh goRight returnLeft rise true orders first
  exact ⟨nonempty, out, (exposed rfl).1, (exposed rfl).2, nested⟩

theorem orders_of_right_excursion_of_conditions {pre middle post : List Run} {a b : Run} {line bound : Nat}
    (checked : check (pre ++ a :: (middle ++ b :: post)) = true)
    (bounded : ∀ r ∈ pre ++ a :: (middle ++ b :: post), r.right ≤ bound)
    (aCross : a.left < line ∧ line < a.right) (bCross : b.left < line ∧ line < b.right)
    (apart : ∀ r ∈ pre ++ middle ++ post, r.right < line ∨ line < r.left)
    (sliceValid : RunConditions (slice (pre ++ a :: (middle ++ b :: post)) line bound))
    (fresh : line ∉ stationAbscissas (pre ++ a :: (middle ++ b :: post)))
    (goRight : a.forward = true) (rise : a.height < b.height)
    (capped : Bool)
    (orders : let core := word (slice (pre ++ a :: (middle ++ b :: post)) line bound)
      CompatibleDrawingOrders (if capped then .east :: (core ++ [.west]) else core))
    (first : Bool) :
    let inside := slice (pre ++ a :: (middle ++ b :: post)) line bound
    ∃ (nonempty : inside ≠ []) (out : TunnelWallOrder first (word inside).get),
      (capped = true → out.InitialPageExposed ∧ out.TerminalPageExposed) ∧ RespectsTraversalNesting out nonempty := by
  obtain ⟨opposite, _, inside⟩ := runs_on_sides_of_two_crossings checked aCross bCross apart
  have goLeft : b.forward = false := by
    cases dir : b.forward
    · rfl
    · exact (opposite (goRight.trans dir.symm)).elim
  have midRight (r : Run) (mem : r ∈ middle) : line < r.left := by
    simpa only [goRight, ite_true] using inside r mem
  exact orders_of_right_excursion_of_connections (RunConnections.of_check checked)
    (ordered_of_check checked) bounded aCross bCross
    (slice_inside_right_excursion checked bounded aCross bCross apart goRight)
    midRight sliceValid fresh goRight goLeft rise capped orders first

theorem exposed_orders_of_right_excursion_of_conditions {pre middle post : List Run} {a b : Run} {line bound : Nat}
    (checked : check (pre ++ a :: (middle ++ b :: post)) = true)
    (bounded : ∀ r ∈ pre ++ a :: (middle ++ b :: post), r.right ≤ bound)
    (aCross : a.left < line ∧ line < a.right) (bCross : b.left < line ∧ line < b.right)
    (apart : ∀ r ∈ pre ++ middle ++ post, r.right < line ∨ line < r.left)
    (sliceValid : RunConditions (slice (pre ++ a :: (middle ++ b :: post)) line bound))
    (fresh : line ∉ stationAbscissas (pre ++ a :: (middle ++ b :: post)))
    (goRight : a.forward = true) (rise : a.height < b.height)
    (orders : CompatibleDrawingOrders
      (.east :: word (slice (pre ++ a :: (middle ++ b :: post)) line bound) ++ [.west]))
    (first : Bool) :
    let inside := slice (pre ++ a :: (middle ++ b :: post)) line bound
    ∃ (nonempty : inside ≠ []) (out : TunnelWallOrder first (word inside).get),
      out.InitialPageExposed ∧ out.TerminalPageExposed ∧ RespectsTraversalNesting out nonempty := by
  obtain ⟨ne, out, exposed, nested⟩ := orders_of_right_excursion_of_conditions checked bounded aCross bCross
    apart sliceValid fresh goRight rise true orders first
  exact ⟨ne, out, (exposed rfl).1, (exposed rfl).2, nested⟩

theorem exposed_orders_of_right_excursion {pre middle post : List Run} {a b : Run} {line bound : Nat}
    (checked : check (pre ++ a :: (middle ++ b :: post)) = true)
    (bounded : ∀ r ∈ pre ++ a :: (middle ++ b :: post), r.right ≤ bound)
    (aCross : a.left < line ∧ line < a.right) (bCross : b.left < line ∧ line < b.right)
    (apart : ∀ r ∈ pre ++ middle ++ post, r.right < line ∨ line < r.left)
    (separate : IsSeparator (pre ++ a :: (middle ++ b :: post)) line)
    (fresh : line ∉ stationAbscissas (pre ++ a :: (middle ++ b :: post)))
    (goRight : a.forward = true) (rise : a.height < b.height)
    (orders : CompatibleDrawingOrders
      (.east :: word (slice (pre ++ a :: (middle ++ b :: post)) line bound) ++ [.west]))
    (first : Bool) :
    let inside := slice (pre ++ a :: (middle ++ b :: post)) line bound
    ∃ (nonempty : inside ≠ []) (out : TunnelWallOrder first (word inside).get),
      out.InitialPageExposed ∧ out.TerminalPageExposed ∧ RespectsTraversalNesting out nonempty := by
  have atBound : IsSeparator (pre ++ a :: (middle ++ b :: post)) bound := by
    intro r mem l h segment split
    have right := (r.point_between_edges (List.all_eq_true.mp (ordered_of_check checked) r mem)
      (r.segment_endpoints_mem segment).2).2
    exact split.2.not_ge (right.trans (bounded r mem))
  exact exposed_orders_of_right_excursion_of_conditions checked bounded aCross bCross apart
    ((RunConditions.of_check checked).slice separate atBound) fresh goRight rise orders first

/-- In length induction, the inside of a rightward rising excursion
with a whole run outside it has a wall order exposing both ports. -/
theorem exposed_orders_of_shorter_right_excursion
    {pre middle post : List Run} {a b : Run} {line bound : Nat}
    (checked : check (pre ++ a :: (middle ++ b :: post)) = true)
    (bounded : ∀ r ∈ pre ++ a :: (middle ++ b :: post), r.right ≤ bound)
    (aCross : a.left < line ∧ line < a.right) (bCross : b.left < line ∧ line < b.right)
    (apart : ∀ r ∈ pre ++ middle ++ post, r.right < line ∨ line < r.left)
    (separate : IsSeparator (pre ++ a :: (middle ++ b :: post)) line)
    (fresh : line ∉ stationAbscissas (pre ++ a :: (middle ++ b :: post)))
    (goRight : a.forward = true) (rise : a.height < b.height)
    (exterior : pre ≠ [] ∨ post ≠ [])
    (smaller : ∀ short, short.length < (word (pre ++ a :: (middle ++ b :: post))).length →
      CompatibleDrawingOrders short)
    (first : Bool) :
    let inside := slice (pre ++ a :: (middle ++ b :: post)) line bound
    ∃ (nonempty : inside ≠ []) (out : TunnelWallOrder first (word inside).get),
      out.InitialPageExposed ∧ out.TerminalPageExposed ∧ RespectsTraversalNesting out nonempty :=
  exposed_orders_of_right_excursion checked bounded aCross bCross apart separate fresh goRight rise
    (smaller _ (capped_word_of_slice_inside_right_excursion_shorter checked bounded aCross bCross
      apart separate goRight exterior)) first

/-- The inside order occupies the interval between the two ray
junctions of the original drawing, with the original nestings and
both boundary pages exposed. -/
theorem exists_exposed_interval_order_of_right_excursion
    {pre middle post : List Run} {a b : Run} {line bound : Nat}
    (checked : check (pre ++ a :: (middle ++ b :: post)) = true)
    (bounded : ∀ r ∈ pre ++ a :: (middle ++ b :: post), r.right ≤ bound)
    (aCross : a.left < line ∧ line < a.right) (bCross : b.left < line ∧ line < b.right)
    (apart : ∀ r ∈ pre ++ middle ++ post, r.right < line ∨ line < r.left)
    (separate : IsSeparator (pre ++ a :: (middle ++ b :: post)) line)
    (fresh : line ∉ stationAbscissas (pre ++ a :: (middle ++ b :: post)))
    (goRight : a.forward = true) (rise : a.height < b.height)
    (orders : CompatibleDrawingOrders
      (.east :: word (slice (pre ++ a :: (middle ++ b :: post)) line bound) ++ [.west]))
    (first : Bool) :
    let full := pre ++ a :: (middle ++ b :: post)
    let inside := slice full line bound
    ∃ interval : JunctionInterval (word full).length (word inside).length,
      (∃ (before after : List Junction) (enter leave : Junction),
        enter.switchWalls = true ∧ leave.switchWalls = true ∧ interval.start = before.length + 1 ∧
        word full = before ++ enter :: (word inside ++ leave :: after)) ∧
      (Segment.ofColumn checked (interval.gap 0)).traversalEndpoints.1 = line ∧
      (Segment.ofColumn checked (interval.gap (Fin.last (word inside).length))).traversalEndpoints.2 = line ∧
      (∀ p, line ≤ (Segment.ofColumn checked (interval.gap p)).left) ∧
      ∃ out : TunnelWallOrder (tunnelPhase first (word full).get (interval.gap 0)) (interval.letters (word full).get),
        out.InitialPageExposed ∧ out.TerminalPageExposed ∧
        ∀ p q, (Segment.ofColumn checked (interval.gap p)).height < (Segment.ofColumn checked (interval.gap q)).height →
          (Segment.ofColumn checked (interval.gap p)).Overlaps (Segment.ofColumn checked (interval.gap q)) →
          InsideTunnel (wallInterval out.wallRank p) (wallInterval out.wallRank q) := by
  let full := pre ++ a :: (middle ++ b :: post)
  let inside := slice full line bound
  let w := word full
  let v := word inside
  obtain ⟨before, after, enter, leave, entering, leaving, read, _, front, back, columns, offset, _, _, _⟩ :=
    word_of_slice_inside_right_excursion checked bounded aCross bCross apart separate goRight
  change w = before ++ enter :: (v ++ leave :: after) at read
  let interval : JunctionInterval w.length v.length := ⟨before.length + 1, by
    simp only [read, List.length_append, List.length_cons]
    omega⟩
  let phase := tunnelPhase first w.get (interval.gap 0)
  obtain ⟨nonempty, out, initial, terminal, nesting⟩ :=
    exposed_orders_of_right_excursion checked bounded aCross bCross apart separate fresh
      goRight rise orders phase
  have atIndex (i : Nat) : before.length + 1 + i - before.length = i + 1 := by omega
  have letters : interval.letters w.get = v.get := by
    funext j
    have boundBefore : before.length ≤ (interval.junction j).val := by
      change before.length ≤ before.length + 1 + j.val
      omega
    have symbol := congrArg (fun xs : List Junction => xs[(interval.junction j).val]?) read
    change w[(interval.junction j).val]? = (before ++ enter :: (v ++ leave :: after))[(interval.junction j).val]? at symbol
    rw [List.getElem?_append_right boundBefore, show (interval.junction j).val - before.length = j.val + 1 from
      atIndex j.val, List.getElem?_cons_succ, List.getElem?_append_left j.isLt,
      List.getElem?_eq_getElem (interval.junction j).isLt, List.getElem?_eq_getElem j.isLt] at symbol
    exact Option.some.inj symbol
  have fullOrd := ordered_of_check checked
  have insideOrd : inside.all Run.wellOrdered = true := by
    apply List.all_eq_true.mpr
    intro r mem
    obtain ⟨s, source, positive, rfl⟩ := mem_slice.mp mem
    exact Run.clipped_ordered (List.all_eq_true.mp fullOrd s source) positive
  let data (rs : List Run) := (Segment.all rs).map (fun s => (s.height, s.traversalEndpoints))
  have allData : data full = front ++ data inside ++ back := columns
  have fullNonempty : full ≠ [] := by simp [full]
  let original (p : Gap v) := Segment.ofColumn checked (interval.gap p)
  let localSeg (p : Gap v) := Segment.ofTraversal nonempty p
  have same (p : Gap v) : (original p).height = (localSeg p).height ∧
      (original p).left = (localSeg p).left ∧ (original p).right = (localSeg p).right ∧
      (original p).traversalEndpoints = (localSeg p).traversalEndpoints := by
    have index : (interval.gap p).val = front.length + p.val := by
      change before.length + 1 + p.val = front.length + p.val
      rw [offset]
    have insideNonempty : inside ≠ [] := nonempty
    have pBound : p.val < (data inside).length := by
      rw [show (data inside).length = (Segment.all inside).length from List.length_map _, Segment.all_length insideNonempty]
      exact p.isLt
    have dataAt : (data full)[(interval.gap p).val]? = (data inside)[p.val]? := by
      rw [allData, index, List.append_assoc, List.getElem?_append_right (Nat.le_add_right _ _),
        Nat.add_sub_cancel_left, List.getElem?_append_left pBound]
    simp only [data, Segment.height, Segment.all_traversalData] at dataAt
    rw [Segment.traversalData_atColumn fullNonempty, Segment.traversalData_atColumn insideNonempty] at dataAt
    obtain ⟨sameHeight, sameEnds⟩ := Prod.mk.inj (Option.some.inj dataAt)
    change (original p).traversalEndpoints = (localSeg p).traversalEndpoints at sameEnds
    obtain ⟨leftOriginal, rightOriginal⟩ := Segment.traversalEndpoints_extrema_of_ordered fullOrd (original p)
    obtain ⟨leftLocal, rightLocal⟩ := Segment.traversalEndpoints_extrema_of_ordered insideOrd (localSeg p)
    rw [sameEnds] at leftOriginal rightOriginal
    exact ⟨sameHeight, leftOriginal.symm.trans leftLocal, rightOriginal.symm.trans rightLocal, sameEnds⟩
  have firstLast : (localSeg 0).traversalEndpoints.1 = line ∧
      (localSeg (Fin.last v.length)).traversalEndpoints.2 = line := by
    let shape (rs : List Run) : Prop := ∀ nonempty : rs ≠ [],
      (Segment.ofTraversal nonempty 0).traversalEndpoints.1 = line ∧
        (Segment.ofTraversal nonempty (Fin.last (word rs).length)).traversalEndpoints.2 = line
    have fullShape : shape inside := by
      rw [show inside = a.clipped line bound :: (middle ++ [b.clipped line bound]) from
        slice_inside_right_excursion checked bounded aCross bCross apart goRight]
      intro nonempty
      obtain ⟨opp, _, _⟩ := runs_on_sides_of_two_crossings checked aCross bCross apart
      have left : b.forward = false := by
        cases dir : b.forward
        · rfl
        · exact (opp (goRight.trans dir.symm)).elim
      exact ⟨(Segment.ofTraversal_initial_endpoint _ _).trans
          (by simp [Run.clipped, goRight, max_eq_left aCross.1.le]),
        (Segment.ofTraversal_terminal_endpoint (a.clipped line bound :: middle) _).trans
          (by simp [Run.clipped, left, max_eq_left bCross.1.le])⟩
    exact fullShape nonempty
  refine ⟨interval, ⟨before, after, enter, leave, entering, leaving, rfl, read⟩, ?_, ?_, ?_, ?_⟩
  · exact (congrArg Prod.fst (same 0).2.2.2).trans firstLast.1
  · exact (congrArg Prod.snd (same (Fin.last v.length)).2.2.2).trans firstLast.2
  · intro p
    let seg := localSeg p
    obtain ⟨r, _, positive, clippedRun⟩ := mem_slice.mp seg.runMem
    have minimum := (seg.run.point_between_edges (List.all_eq_true.mp insideOrd _ seg.runMem)
      (seg.run.segment_endpoints_mem seg.segmentMem).1).1
    rw [← clippedRun, (Run.clipped_bounds positive).1] at minimum
    exact (same p).2.1.symm ▸ (Nat.le_max_left _ _).trans minimum
  change ∃ out : TunnelWallOrder phase (interval.letters w.get), _
  rw [letters]
  refine ⟨out, initial, terminal, ?_⟩
  intro p q lower overlaps
  change (original p).height < (original q).height at lower
  change (original p).left < (original q).right ∧ (original q).left < (original p).right at overlaps
  obtain ⟨hp, lp, rp, _⟩ := same p
  obtain ⟨hq, lq, rq, _⟩ := same q
  exact nesting p q (by rw [← hp, ← hq]; exact lower)
    ⟨by rw [← lp, ← rq]; exact overlaps.1, by rw [← lq, ← rp]; exact overlaps.2⟩

/-- Apply the interval construction when the capped word is shorter. -/
theorem exists_exposed_interval_order_of_shorter_right_excursion
    {pre middle post : List Run} {a b : Run} {line bound : Nat}
    (checked : check (pre ++ a :: (middle ++ b :: post)) = true)
    (bounded : ∀ r ∈ pre ++ a :: (middle ++ b :: post), r.right ≤ bound)
    (aCross : a.left < line ∧ line < a.right) (bCross : b.left < line ∧ line < b.right)
    (apart : ∀ r ∈ pre ++ middle ++ post, r.right < line ∨ line < r.left)
    (separate : IsSeparator (pre ++ a :: (middle ++ b :: post)) line)
    (fresh : line ∉ stationAbscissas (pre ++ a :: (middle ++ b :: post)))
    (goRight : a.forward = true) (rise : a.height < b.height)
    (exterior : pre ≠ [] ∨ post ≠ [])
    (smaller : ∀ short, short.length < (word (pre ++ a :: (middle ++ b :: post))).length →
      CompatibleDrawingOrders short)
    (first : Bool) :
    let full := pre ++ a :: (middle ++ b :: post)
    let inside := slice full line bound
    ∃ interval : JunctionInterval (word full).length (word inside).length,
      (∃ (before after : List Junction) (enter leave : Junction),
        enter.switchWalls = true ∧ leave.switchWalls = true ∧ interval.start = before.length + 1 ∧
        word full = before ++ enter :: (word inside ++ leave :: after)) ∧
      (Segment.ofColumn checked (interval.gap 0)).traversalEndpoints.1 = line ∧
      (Segment.ofColumn checked (interval.gap (Fin.last (word inside).length))).traversalEndpoints.2 = line ∧
      (∀ p, line ≤ (Segment.ofColumn checked (interval.gap p)).left) ∧
      ∃ out : TunnelWallOrder (tunnelPhase first (word full).get (interval.gap 0)) (interval.letters (word full).get),
        out.InitialPageExposed ∧ out.TerminalPageExposed ∧
        ∀ p q, (Segment.ofColumn checked (interval.gap p)).height < (Segment.ofColumn checked (interval.gap q)).height →
          (Segment.ofColumn checked (interval.gap p)).Overlaps (Segment.ofColumn checked (interval.gap q)) →
          InsideTunnel (wallInterval out.wallRank p) (wallInterval out.wallRank q) :=
  exists_exposed_interval_order_of_right_excursion checked bounded aCross bCross apart separate fresh
    goRight rise (smaller _ (capped_word_of_slice_inside_right_excursion_shorter checked bounded
      aCross bCross apart separate goRight exterior)) first

end MapFolding.RayDiagram

namespace MapFolding.StackAssembly

/-- A separated wall order already exposes each joining endpoint
in the restriction to its own block. -/
theorem portExposed_of_separated_layout {n : Nat} {word : Fin n → Junction} {first : Bool}
    {upper : Fin (n + 1) → Bool} (layout : TunnelWallOrder first word)
    (separated : ∀ i j, upper i = false → upper j = true →
      BelowTunnel (wallInterval layout.wallRank i) (wallInterval layout.wallRank j))
    {j k : Fin n} (parity : j.val % 2 = k.val % 2)
    (joins : joinsBlocks upper j) (internal : ¬ joinsBlocks upper k) (a b : Bool) :
    PortExposed upper layout.wallRank (link word j a) (link word k b) := by
  have ne : j ≠ k := fun eq => internal (eq ▸ joins)
  have across {p q : Wall n} (low : upper p.2 = false) (high : upper q.2 = true) :
      (layout.wallRank p).val < (layout.wallRank q).val := by
    have h := separated p.2 q.2 low high
    have po := layout.ordered p.2
    have qo := layout.ordered q.2
    rcases p with ⟨a, i⟩
    rcases q with ⟨b, j⟩
    cases a <;> cases b <;> simp only [BelowTunnel, wallInterval, Fin.lt_def] at h po qo ⊢ <;> omega
  have compare (p q : Wall n) :
      wallCoordinate upper layout.wallRank p < wallCoordinate upper layout.wallRank q ↔
        (layout.wallRank p).val < (layout.wallRank q).val := by
    cases left : upper p.2 <;> cases right : upper q.2
    · exact wallCoordinate_lt_within upper layout.wallRank (left.trans right.symm)
    · exact iff_of_true (wallCoordinate_lt_across upper layout.wallRank left right) (across left right)
    · exact iff_of_false (wallCoordinate_lt_across upper layout.wallRank right left).not_gt
        (across right left).not_gt
    · exact wallCoordinate_lt_within upper layout.wallRank (left.trans right.symm)
  apply (join_internal_noncrossing_iff_exposed upper layout.wallRank joins internal a b).mp
  intro cross
  exact layout.links j k ne parity a b ((alternates_of_comparisons compare _ _ _ _).mp cross)

end MapFolding.StackAssembly

namespace MapFolding.JunctionInterval

open StackAssembly TunnelInsertion

/-- Lift an interval order with both endpoints exposed to an order
of its columns at their original indices. -/
theorem exists_exposed_partial_wall_order {n length : Nat}
    (interval : JunctionInterval n length) {first : Bool} {word : Fin n → Junction}
    (layout : TunnelWallOrder (tunnelPhase first word (interval.gap 0)) (interval.letters word))
    (initial : layout.InitialPageExposed) (terminal : layout.TerminalPageExposed) :
    ∃ result : PartialWallOrder first word interval.columns,
      (∀ p : Wall length, result.coord (interval.wall p) = (layout.wallRank p).val) ∧
      ∀ j, ¬ RetainedCut interval.columns j → ∀ p ∈ interval.columns,
        (p = j.castSucc ∨ p = j.succ) → ∀ a, result.Exposed (j.val % 2) (a, p) := by
  let walls := PartialWallOrder.restrict layout Finset.univ
  obtain ⟨lifted, ranks, openPorts⟩ := interval.exists_transferred_partial_wall_order_for_side walls
  change PartialWallOrder first word interval.columns at lifted
  refine ⟨lifted, fun p => ranks p (Finset.mem_univ _), ?_⟩
  intro j edge p mem incident a
  have firstFree : walls.Exposed (1 % 2) (a, 0) :=
    fun k _ parity b => initial k parity a b
  have lastFree : walls.Exposed (length % 2) (a, Fin.last length) :=
    fun k _ parity b => terminal k parity a b
  rcases incident with rfl | rfl
  · have endpoint : j.val = interval.start + length := by
      have within := interval.mem_columns_iff_bounds.mp mem
      have missing : j.succ ∉ interval.columns := fun m => edge ⟨mem, m⟩
      rw [interval.mem_columns_iff_bounds] at missing
      simp only [Fin.val_castSucc, Fin.val_succ] at within missing
      omega
    have atP : interval.gap (Fin.last length) = j.castSucc := Fin.ext endpoint.symm
    have exposed := openPorts length (a, Fin.last length) (Finset.mem_univ _) lastFree
    simpa only [JunctionInterval.columns, JunctionInterval.wall, atP, ← endpoint] using exposed
  · have endpoint : j.val + 1 = interval.start := by
      have within := interval.mem_columns_iff_bounds.mp mem
      have missing : j.castSucc ∉ interval.columns := fun m => edge ⟨m, mem⟩
      rw [interval.mem_columns_iff_bounds] at missing
      simp only [Fin.val_castSucc, Fin.val_succ] at within missing
      omega
    have atP : interval.gap 0 = j.succ := Fin.ext endpoint.symm
    have sameParity : (interval.start + 1) % 2 = j.val % 2 := by omega
    have exposed := openPorts 1 (a, 0) (Finset.mem_univ _) firstFree
    simpa only [JunctionInterval.columns, JunctionInterval.wall, atP, sameParity] using exposed

end MapFolding.JunctionInterval
