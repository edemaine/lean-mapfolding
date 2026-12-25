import MapFolding.CeilingCapOrders
import MapFolding.SeparatorShortcut

/-! Enclosing tunnels at both ends of an interval supply a wall order
with both interfaces exposed. -/

namespace MapFolding.JunctionInterval

open StackAssembly TunnelWallOrder TunnelInsertion

/-- The preceding enclosing tunnel exposes the initial port of a
restriction that preserves all wall comparisons. -/
theorem initial_page_exposed_of_enclosing_previous
    {n length : Nat} (interval : JunctionInterval n length)
    {first : Bool} {labels : Fin n → Junction} (layout : TunnelWallOrder first labels)
    (left : Fin n) (atLeft : left.val + 1 = interval.start)
    (before : ∀ p ∈ interval.columns,
      InsideTunnel (wallInterval layout.wallRank p) (wallInterval layout.wallRank left.castSucc))
    (out : TunnelWallOrder (tunnelPhase first labels (interval.gap 0)) (interval.letters labels))
    (compare : ∀ a b : Wall length, out.wallRank a < out.wallRank b ↔
      layout.wallRank (interval.wall a) < layout.wallRank (interval.wall b)) :
    out.InitialPageExposed := by
  have beginGap : interval.gap 0 = left.succ := Fin.ext (by simpa [gap] using atLeft.symm)
  have limits (p : Fin (n + 1)) (mem : p ∈ interval.columns) (a : Bool) :
      layout.wallRank (false, left.castSucc) < layout.wallRank (a, p) ∧
      layout.wallRank (a, p) < layout.wallRank (true, left.castSucc) := by
    obtain ⟨lo, hi⟩ := before p mem
    have well := layout.ordered p
    cases a
    · exact ⟨lo, well.trans hi⟩
    · exact ⟨lo.trans well, hi⟩
  intro k page a b
  change ¬ BetweenWalls (out.wallRank (b, k.castSucc)).val
    (out.wallRank (b ^^ ((interval.letters labels) k).switchWalls, k.succ)).val
    (out.wallRank (a, 0)).val
  intro between
  let orig := interval.junction k
  have kValue : orig.val = interval.start + k.val := rfl
  have different : orig ≠ left := by
    intro eq
    have v := congrArg Fin.val eq
    omega
  have parity : orig.val % 2 = left.val % 2 := by omega
  have between' : BetweenWalls (layout.wallRank (b, orig.castSucc)).val
      (layout.wallRank (b ^^ (labels orig).switchWalls, orig.succ)).val
      (layout.wallRank (a, left.succ)).val := by
    have transfer : BetweenWalls (out.wallRank (b, k.castSucc)).val
        (out.wallRank (b ^^ ((interval.letters labels) k).switchWalls, k.succ)).val
        (out.wallRank (a, 0)).val ↔
      BetweenWalls (layout.wallRank (b, orig.castSucc)).val
        (layout.wallRank (b ^^ (labels orig).switchWalls, orig.succ)).val
        (layout.wallRank (a, left.succ)).val := by
      simp only [BetweenWalls, ← Fin.lt_def, compare, wall, gap_castSucc, gap_succ,
        beginGap, letters, Function.comp_apply, orig]
    exact transfer.mp between
  let tag := a ^^ (labels left).switchWalls
  have exposedOuter := (layout.link_endpoints_between_iff different parity b tag).mpr
    (by simpa [tag, Bool.xor_assoc] using between')
  obtain ⟨lb, ub⟩ := limits orig.castSucc (interval.gap_castSucc k ▸ interval.gap_mem k.castSucc) b
  obtain ⟨ld, ud⟩ := limits orig.succ (interval.gap_succ k ▸ interval.gap_mem k.succ)
    (b ^^ (labels orig).switchWalls)
  cases h : tag <;> rw [h] at exposedOuter
  · exact exposedOuter.elim (fun p => lb.not_gt p.1) (fun p => ld.not_gt p.1)
  · exact exposedOuter.elim (fun p => ud.not_gt p.2) (fun p => ub.not_gt p.2)

/-- If the preceding and following tunnels enclose an interval, its
order has both boundary pages exposed. The restriction preserves
every comparison of retained walls. -/
theorem exists_layout_exposed_of_enclosing_end_tunnels
    {n length : Nat} (interval : JunctionInterval n length)
    {first : Bool} {labels : Fin n → Junction} (layout : TunnelWallOrder first labels)
    (left right : Fin n) (atLeft : left.val + 1 = interval.start)
    (atRight : interval.start + length = right.val)
    (before : ∀ p ∈ interval.columns,
      InsideTunnel (wallInterval layout.wallRank p) (wallInterval layout.wallRank left.castSucc))
    (after : ∀ p ∈ interval.columns,
      InsideTunnel (wallInterval layout.wallRank p) (wallInterval layout.wallRank right.succ)) :
    ∃ out : TunnelWallOrder (tunnelPhase first labels (interval.gap 0)) (interval.letters labels),
      out.InitialPageExposed ∧ out.TerminalPageExposed ∧
        ∀ a b : Wall length, out.wallRank a < out.wallRank b ↔
          layout.wallRank (interval.wall a) < layout.wallRank (interval.wall b) := by
  obtain ⟨out, terminal, compare⟩ :=
    interval.exists_layout_with_terminal_page_of_enclosing_next_preserving_order layout right atRight after
  exact ⟨out, interval.initial_page_exposed_of_enclosing_previous layout left atLeft before out compare,
    terminal, compare⟩

end MapFolding.JunctionInterval

namespace MapFolding.RayDiagram

open GluingCandidate RayMatching

private theorem unmarked_checks_against_of_rightmost {r : Run} {below : List Run}
    (ordered : r.wellOrdered = true) (unmarked : r.marks = [])
    (rightmost : ∀ s ∈ below, s.right < r.right) :
    ChecksAgainst r below := by
  refine ⟨ordered, by simp [unmarked], ?_⟩
  intro l u segment covered
  have only : r.segments = [(r.left, r.right)] := by
    simp only [Run.segments, Run.points, unmarked, List.map_nil, Run.left, Run.right,
      Run.forward, Nat.min_def, Nat.max_def]
    split <;> rename_i dir <;> simp at dir ⊢ <;> omega
  rw [only] at segment
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.mem_singleton.mp segment)
  have width := r.segment_lt ordered (only.symm ▸ List.mem_singleton_self (r.left, r.right))
  obtain ⟨lower, lm, _, _, reaches⟩ := (constrained_iff ..).mp covered (r.right - 1) (by omega) (by omega)
  have tooShort := rightmost lower lm
  omega

/-- Add two unmarked caps going to the right of a drawing that starts
rightward and ends leftward. The cap attached farther left is higher. -/
theorem double_cap_run_conditions
    {head last : Run} {middle : List Run} {bound level : Nat}
    (valid : check (head :: (middle ++ [last])) = true)
    (heading : head.forward = true) (ending : last.forward = false)
    (staggered : head.start < last.finish)
    (within : ∀ r ∈ head :: (middle ++ [last]), r.right ≤ bound)
    (low : ∀ r ∈ head :: (middle ++ [last]), r.height < level)
    (clearStart : ∀ r ∈ head :: (middle ++ [last]), head.height < r.height → r.covers head.start = false)
    (clearFinish : ∀ r ∈ head :: (middle ++ [last]), last.height < r.height → r.covers last.finish = false) :
    let start : Run := ⟨bound + 2, head.start, level + 1, []⟩
    let finish : Run := ⟨last.finish, bound + 1, level, []⟩
    let capped := start :: (head :: (middle ++ [last])) ++ [finish]
    RunConnections capped ∧ RunConditions capped := by
  let core := head :: (middle ++ [last])
  let start : Run := ⟨bound + 2, head.start, level + 1, []⟩
  let finish : Run := ⟨last.finish, bound + 1, level, []⟩
  let capped := start :: core ++ [finish]
  have old := RunConnections.of_check valid
  have headBound : head.start ≤ bound := (le_max_left _ _).trans (within head List.mem_cons_self)
  have lastMem : last ∈ core := List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self)
  have lastBound : last.finish ≤ bound := (le_max_right _ _).trans (within last lastMem)
  have startDir : start.forward = false := by
    exact decide_eq_false (show ¬ bound + 2 < head.start by omega)
  have finishDir : finish.forward = true := by
    exact decide_eq_true (show last.finish < bound + 1 by omega)
  have startRight : start.right = bound + 2 := by
    change max (bound + 2) head.start = bound + 2
    exact max_eq_left (by omega)
  have finishRight : finish.right = bound + 1 := by
    change max last.finish (bound + 1) = bound + 1
    exact max_eq_right (by omega)
  have finishLeft : finish.left = last.finish := by
    change min last.finish (bound + 1) = last.finish
    exact min_eq_left (by omega)
  have startOrder : start.wellOrdered = true := by
    simp [start, Run.wellOrdered, Run.points, Run.forward, show ¬ bound + 2 < head.start by omega,
      show head.start < bound + 2 by omega]
  have finishOrder : finish.wellOrdered = true := by
    simp [finish, Run.wellOrdered, Run.points, Run.forward, show last.finish < bound + 1 by omega]
  have moreBounds (s : Run) (mem : s ∈ core ++ [finish]) : s.right ≤ bound + 1 := by
    rcases List.mem_append.mp mem with prev | last
    · exact (within s prev).trans (Nat.le_succ _)
    · obtain rfl := List.mem_singleton.mp last
      exact finishRight.le
  have conditions : RunConditions capped := by
    have withEnd : RunConditions (core ++ [finish]) := by
      have insert := RunConditions.insert_highest_iff (before := core) (after := []) (top := finish)
        (fun r hr => low r (by simpa only [List.append_nil] using hr))
      apply insert.mpr
      simpa only [List.append_nil] using And.intro (RunConditions.of_check valid)
        (unmarked_checks_against_of_rightmost finishOrder rfl
          (fun s mem => (within s mem).trans_lt (by rw [finishRight]; omega)))
    have highest (s : Run) (sm : s ∈ core ++ [finish]) : s.height < start.height := by
      rcases List.mem_append.mp sm with inCore | atEnd
      · exact (low s inCore).trans (Nat.lt_succ_self _)
      · obtain rfl := List.mem_singleton.mp atEnd
        exact Nat.lt_succ_self _
    exact (RunConditions.insert_highest_iff (before := []) (after := core ++ [finish]) (top := start)
      (fun s sm => highest s (by simpa only [List.nil_append] using sm))).mpr
        ⟨withEnd, unmarked_checks_against_of_rightmost startOrder rfl
          (fun s sm => (moreBounds s sm).trans_lt (by rw [startRight]; omega))⟩
  have capsMem (s : Run) (mem : s ∈ capped) : s = start ∨ s ∈ core ∨ s = finish := by
    simpa only [capped, List.mem_cons, List.mem_append, List.mem_singleton, List.not_mem_nil, or_false, or_assoc] using mem
  have stationList : stationAbscissas capped = start.start :: (stationAbscissas core ++ [finish.finish]) := by
    simp [capped, core, stationAbscissas, start, finish, List.map_append, List.append_assoc]
  have oldBound (p : Nat) (mem : p ∈ stationAbscissas core) : p ≤ bound := by
    change p ∈ head.start :: core.map Run.finish at mem
    rcases List.mem_cons.mp mem with rfl | finishMem
    · exact headBound
    · obtain ⟨s, sm, rfl⟩ := List.mem_map.mp finishMem
      exact (le_max_right _ _).trans (within s sm)
  have stations : (stationAbscissas capped).Nodup := by
    rw [stationList, List.nodup_cons, List.nodup_append]
    refine ⟨?_, old.stations, by simp, ?_⟩
    · intro p
      rcases List.mem_append.mp p with oldStation | newStation
      · have h := oldBound start.start oldStation
        change bound + 2 ≤ bound at h
        omega
      · have h := List.mem_singleton.mp newStation
        change bound + 2 = bound + 1 at h
        omega
    · intro p pm q qm eq
      obtain rfl := List.mem_singleton.mp qm
      have h := oldBound p pm
      change p = bound + 1 at eq
      omega
  have marks (s : Run) (mem : s ∈ capped) (m : Mark) (mm : m ∈ s.marks) :
      m.1 ∉ stationAbscissas capped := by
    rcases capsMem s mem with rfl | orig | rfl
    · exact (List.not_mem_nil mm).elim
    · have bnd := (s.mark_inside (List.all_eq_true.mp (ordered_of_check valid) s orig) mm).2.trans_le
        (within s orig)
      rw [stationList]
      intro bad
      rcases List.mem_cons.mp bad with startMem | rest
      · change m.1 = bound + 2 at startMem
        omega
      · rcases List.mem_append.mp rest with oldMem | finalMem
        · exact old.marks s orig m mm oldMem
        · have eq := List.mem_singleton.mp finalMem
          change m.1 = bound + 1 at eq
          omega
    · exact (List.not_mem_nil mm).elim
  have firstJoin : joins capped start head = true := by
    have changes : (start.forward != head.forward) = true := by simp [startDir, heading]
    simp only [joins, show start.finish = head.start from rfl, beq_self_eq_true, changes, Bool.true_and,
      List.all_eq_true]
    intro r mem
    have below : head.height < start.height := Nat.lt_succ_of_lt (low head List.mem_cons_self)
    rw [min_eq_right below.le, max_eq_left below.le]
    rcases capsMem r mem with rfl | original | rfl
    · simp
    · by_cases higher : head.height < r.height
      · simp [clearStart r original higher]
      · simp [higher]
    · have misses : finish.covers head.start = false := by
        simp [Run.covers, finishLeft, staggered.not_ge]
      simp [misses]
  have lastJoin : joins capped last finish = true := by
    have changes : (last.forward != finish.forward) = true := by simp [ending, finishDir]
    simp only [joins, show finish.start = last.finish from rfl, beq_self_eq_true, changes, Bool.true_and,
      List.all_eq_true]
    intro r mem
    have below : last.height < finish.height := low last lastMem
    rw [min_eq_left below.le, max_eq_right below.le]
    rcases capsMem r mem with rfl | original | rfl
    · simp [show ¬ start.height < finish.height from by dsimp [start, finish]; omega]
    · by_cases higher : last.height < r.height
      · simp [clearFinish r original higher]
      · simp [higher]
    · simp
  have oldJoin {u v : Run} (edge : (u,v) ∈ core.zip core.tail) : joins capped u v = true := by
    have oldJoin := old.connectors u v edge
    change joins core u v = true at oldJoin
    have ubound : max u.height v.height ≤ finish.height :=
      max_le (low u (List.of_mem_zip edge).1).le (low v (List.mem_of_mem_tail (List.of_mem_zip edge).2)).le
    have highStart : ¬ start.height < max u.height v.height :=
      fun h => h.not_ge (ubound.trans (Nat.le_succ _))
    have highFinish : ¬ finish.height < max u.height v.height := ubound.not_gt
    have noStart : ¬ (min u.height v.height < start.height ∧ start.height < max u.height v.height) :=
      fun h => highStart h.2
    have noFinish : ¬ (min u.height v.height < finish.height ∧ finish.height < max u.height v.height) :=
      fun h => highFinish h.2
    simpa only [capped, joins, List.all_cons, List.all_append, List.all_nil, noStart, noFinish,
      decide_false, Bool.false_and, Bool.not_false, Bool.true_and, Bool.and_true] using oldJoin
  have zipLast : (core ++ [finish]).zip (core ++ [finish]).tail =
      core.zip core.tail ++ [(last, finish)] := by
    simpa [core] using zip_tail_at_crossing (head :: middle) [finish] last
  have zipFull : capped.zip capped.tail =
      (start, head) :: (core.zip core.tail ++ [(last, finish)]) := by
    change (start :: (core ++ [finish])).zip (core ++ [finish]) = _
    have headEq : core ++ [finish] = head :: ((middle ++ [last]) ++ [finish]) := rfl
    rw [headEq, List.zip_cons_cons]
    exact congrArg (List.cons (start, head)) zipLast
  have connectors (u v : Run) (edge : (u,v) ∈ capped.zip capped.tail) : joins capped u v = true := by
    rw [zipFull] at edge
    rcases List.mem_cons.mp edge with same | tail
    · cases same
      exact firstJoin
    · rcases List.mem_append.mp tail with old | last
      · exact oldJoin old
      · obtain eq := List.mem_singleton.mp last
        cases eq
        exact lastJoin
  exact ⟨⟨stations, connectors, marks⟩, conditions⟩

end MapFolding.RayDiagram

namespace MapFolding.RayDiagram

open ComponentAssembly GluingCandidate RayFaceAccounting RayDiagram.Segment StackAssembly

private theorem columnData_get {runs : List Run} (ok : check runs = true)
    (p : Gap (RayDiagram.word runs)) :
    ((Segment.all runs).map (fun s => (s.height, s.traversalEndpoints)))[p.val]? =
      some ((Segment.ofColumn ok p).height, (Segment.ofColumn ok p).traversalEndpoints) := by
  have nonempty : runs ≠ [] := by
    rintro rfl
    contradiction
  have index : p.val < (Segment.all runs).length := (Segment.all_length nonempty).symm ▸ p.isLt
  rw [List.getElem?_map, List.getElem?_eq_getElem index]
  rfl

private theorem columnData_drawn
    {w : List Junction} {x : WordPoint w → Nat} {h : RunIndex w → Nat}
    (order : WordDrawingOrder x h) (injective : Function.Injective h)
    {runs : List Run} (ok : check runs = true) (drawn : drawWord x h = runs)
    (p : Gap w) (q : Gap (RayDiagram.word runs)) (index : p.val = q.val) :
    ((Segment.all runs).map (fun s => (s.height, s.traversalEndpoints)))[q.val]? =
      some ((gapSegment order injective p).height, (gapSegment order injective p).traversalEndpoints) := by
  have read : RayDiagram.word runs = w := drawn ▸ word_drawWord_of_order order
  have eq := CeilingCut.cast_gapSegment_eq_ofColumn order injective ok drawn p
  have col : q = Fin.cast (congrArg (fun w => w.length + 1) read.symm) p := Fin.ext index.symm
  rw [← col] at eq
  have castData {rs ts : List Run} (e : rs = ts) (s : Segment rs) :
      let t := cast (congrArg Segment e) s
      (t.height, t.traversalEndpoints) = (s.height, s.traversalEndpoints) := by
    cases e
    rfl
  exact (columnData_get ok q).trans (congrArg some (eq ▸ castData drawn (gapSegment order injective p)))

private theorem word_double_cap {core : List Run} (nonempty : core ≠ []) {a b : Run}
    (aEmpty : a.marks = []) (bEmpty : b.marks = [])
    (higherStart : ∀ r ∈ core, r.height < a.height)
    (higherFinish : ∀ r ∈ core, r.height < b.height) :
    word (a :: core ++ [b]) = .east :: (word core ++ [.west]) := by
  obtain ⟨front, rear, eq⟩ : ∃ front rear, core = front ++ [rear] :=
    ⟨core.dropLast, core.getLast nonempty, (List.dropLast_append_getLast nonempty).symm⟩
  have back := word_snoc_unmarked front rear b bEmpty
  rw [← eq, ite_eq_right (not_lt_of_gt (higherFinish rear (by rw [eq]; simp)))] at back
  cases core with
  | nil => contradiction
  | cons head rest =>
    change word (a :: (head :: rest ++ [b])) = _
    simpa [word, aEmpty, higherStart head (by simp)] using congrArg (List.cons Junction.east) back

private theorem traversalExtrema {runs : List Run} (checked : check runs = true) (s : Segment runs) :
    min s.traversalEndpoints.1 s.traversalEndpoints.2 = s.left ∧
    max s.traversalEndpoints.1 s.traversalEndpoints.2 = s.right := by
  have width := (s.nonempty checked).le
  cases dir : s.run.forward <;> simp [traversalEndpoints, dir, min_eq_left width, max_eq_right width,
    min_eq_right width, max_eq_left width]

/-- The initial cap encloses the interior and exposes its initial
port. An optional final cap also exposes the terminal port. -/
theorem orders_of_compatible_return_caps
    {head last : Run} {middle : List Run} {bound level : Nat}
    (valid : check (head :: (middle ++ [last])) = true)
    (heading : head.forward = true) (ending : last.forward = false)
    (staggered : head.start < last.finish)
    (within : ∀ r ∈ head :: (middle ++ [last]), r.right ≤ bound)
    (low : ∀ r ∈ head :: (middle ++ [last]), r.height < level)
    (clearStart : ∀ r ∈ head :: (middle ++ [last]), head.height < r.height → r.covers head.start = false)
    (clearFinish : ∀ r ∈ head :: (middle ++ [last]), last.height < r.height → r.covers last.finish = false)
    (pastEnds : ∀ s : Segment (head :: (middle ++ [last])), last.finish < s.right)
    (finishCap : Bool)
    (orders : CompatibleDrawingOrders
      (.east :: (word (head :: (middle ++ [last])) ++ if finishCap then [.west] else [])))
    (first : Bool) :
    let w := word (head :: (middle ++ [last]))
    ∃ out : TunnelWallOrder first w.get,
      out.InitialPageExposed ∧ (finishCap = true → out.TerminalPageExposed) ∧
      ∀ p q : Gap w, (Segment.ofColumn valid p).height < (Segment.ofColumn valid q).height →
        (Segment.ofColumn valid p).Overlaps (Segment.ofColumn valid q) →
        InsideTunnel (wallInterval out.wallRank p) (wallInterval out.wallRank q) := by
  let core := head :: (middle ++ [last])
  let w := word core
  let start : Run := ⟨bound + 2, head.start, level + 1, []⟩
  let finish : Run := ⟨last.finish, bound + 1, level, []⟩
  let capped := start :: core ++ (if finishCap then [finish] else [])
  let mirror (x : Nat) := bound + 2 - x
  let norm := orientRight capped (bound + 2)
  let whole := word norm
  obtain ⟨doublePath, doubleConditions⟩ :=
    double_cap_run_conditions valid heading ending staggered within low clearStart clearFinish
  have path : RunConnections capped := by
    cases cap : finishCap
    · simpa only [capped, cap, Bool.false_eq_true, ite_false, List.append_nil] using
        (RunConnections.prefix (pre := start :: core) (post := [finish]) doublePath)
    · simpa only [capped, cap, ite_true] using doublePath
  have conditions : RunConditions capped := by
    cases cap : finishCap
    · have startOrder : start.wellOrdered = true := by
        have order := doubleConditions.ordered
        exact List.all_eq_true.mp order start List.mem_cons_self
      have inserted := RunConditions.insert_highest_iff (before := []) (after := core) (top := start)
        (fun r mem => by
          have below := low r mem
          change r.height < level + 1
          omega)
      have topCheck := unmarked_checks_against_of_rightmost startOrder
        (show start.marks = [] from rfl) (fun r mem => by
          have right := within r mem
          change r.right < max (bound + 2) head.start
          omega)
      simpa only [capped, cap, Bool.false_eq_true, ite_false, List.append_nil, List.nil_append] using
        inserted.mpr ⟨RunConditions.of_check valid, topCheck⟩
    · simpa only [capped, cap, ite_true] using doubleConditions
  have headBound : head.start ≤ bound := (le_max_left _ _).trans (within head List.mem_cons_self)
  have lastMem : last ∈ core := List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self)
  have startDir : start.forward = false :=
    decide_eq_false (show ¬ bound + 2 < head.start by omega)
  have rightBound (r : Run) (rm : r ∈ capped) : r.right ≤ bound + 2 := by
    change r ∈ start :: (core ++ if finishCap then [finish] else []) at rm
    rcases List.mem_cons.mp rm with rfl | rest
    · change max (bound + 2) head.start ≤ bound + 2
      omega
    rcases List.mem_append.mp rest with inCore | eq
    · exact (within r inCore).trans (by omega)
    · cases cap : finishCap
      · simp [cap] at eq
      · obtain rfl := List.mem_singleton.mp (by simpa only [cap, ite_true] using eq)
        change max last.finish (bound + 1) ≤ bound + 2
        have lastBound := (le_max_right _ _).trans (within last lastMem)
        omega
  have normOk : check norm = true := check_orientRight
    (fun r rm p pm => ((r.point_between_edges (List.all_eq_true.mp conditions.ordered r rm) pm).2).trans
      (rightBound r rm)) path conditions (by simp [capped])
  have read : whole = .east :: (w ++ if finishCap then [.west] else []) := by
    rw [show whole = word capped from word_orientRight capped _]
    cases cap : finishCap
    · have headLow := low head List.mem_cons_self
      simp [capped, cap, core, w, word, start, show head.height < level + 1 by omega]
    · simpa only [capped, cap, ite_true] using
        word_double_cap (core := core) (a := start) (b := finish) (by simp [core]) rfl rfl
          (fun r mem => (low r mem).trans (Nat.lt_succ_self _)) low
  have length : whole.length = w.length + (if finishCap then 2 else 1) := by
    rw [read]
    cases finishCap <;> simp
  let interval : JunctionInterval whole.length w.length := ⟨1, by rw [length]; cases finishCap <;> simp <;> omega⟩
  obtain ⟨xs, hs, ord, inj, stations, drawn⟩ := exists_indexed_drawing_of_check normOk
  have compat : CompatibleDrawingOrders whole := read.symm ▸ orders
  obtain ⟨layout, nesting⟩ := compat xs hs ord inj (fun {_ _} => stations) (drawn.symm ▸ normOk) first
  let data {runs : List Run} (s : Segment runs) := (s.height, s.traversalEndpoints)
  let reflect (t : Nat × Nat × Nat) : Nat × Nat × Nat := (t.1, mirror t.2.1, mirror t.2.2)
  have allData : (Segment.all norm).map data =
      [(start.height, mirror start.start, mirror start.finish)] ++
        ((Segment.all core).map data).map reflect ++
        (if finishCap then [(finish.height, mirror finish.start, mirror finish.finish)] else []) := by
    have atHead : (capped.head?.map Run.forward).getD false = false := startDir
    have reflected := orientRight_traversalData capped (bound + 2)
    simp only [atHead, Bool.false_eq_true, ite_false] at reflected
    change (Segment.all norm).map data = ((Segment.all capped).map data).map reflect at reflected
    rw [reflected]
    dsimp only [data, Segment.height]
    rw [Segment.all_traversalData capped, Segment.all_traversalData core]
    cases finishCap <;> simp [capped, start, finish, Run.points, reflect, List.flatMap_append]
  have oldLength : ((Segment.all core).map data).length = w.length + 1 := by
    rw [List.length_map, Segment.all_length (by simp [core])]
  have mapped (p : Gap w) :
      (gapSegment ord inj (interval.gap p)).height = (Segment.ofColumn valid p).height ∧
      (gapSegment ord inj (interval.gap p)).traversalEndpoints =
        (mirror (Segment.ofColumn valid p).traversalEndpoints.1,
          mirror (Segment.ofColumn valid p).traversalEndpoints.2) := by
    let q := interval.gap p
    have qIndex : q.val = p.val + 1 := by change 1 + p.val = p.val + 1; omega
    have readP := columnData_drawn ord inj normOk drawn q q rfl
    change ((Segment.all norm).map data)[q.val]? = _ at readP
    simp only [allData, List.cons_append, List.nil_append, qIndex, List.getElem?_cons_succ] at readP
    have beforeEnd : p.val < (((Segment.all core).map data).map reflect).length := by
      rw [List.length_map, oldLength]
      exact p.isLt
    rw [List.getElem?_append_left beforeEnd, List.getElem?_map, columnData_get valid p] at readP
    exact Prod.mk.inj (Option.some.inj readP).symm
  let old (p : Gap w) := Segment.ofColumn valid p
  let new (q : Gap whole) := gapSegment ord inj q
  have oldBounds (p : Gap w) : (old p).left ≤ bound ∧ (old p).right ≤ bound := by
    have hi := ((old p).bounds valid).2.trans (within (old p).run (old p).runMem)
    exact ⟨((old p).nonempty valid).le.trans hi, hi⟩
  have positions (p : Gap w) : (new (interval.gap p)).left = mirror (old p).right ∧
      (new (interval.gap p)).right = mirror (old p).left := by
    have extents := traversalExtrema (drawn.symm ▸ normOk) (new (interval.gap p))
    rw [(mapped p).2] at extents
    obtain ⟨l, r⟩ := oldBounds p
    have width := (old p).nonempty valid
    have swapped : mirror (old p).right ≤ mirror (old p).left := by dsimp [mirror]; omega
    change mirror (Segment.ofColumn valid p).right ≤ mirror (Segment.ofColumn valid p).left at swapped
    cases dir : (Segment.ofColumn valid p).run.forward
    · simp only [traversalEndpoints, dir, Bool.false_eq_true, ite_false,
        min_eq_left swapped, max_eq_right swapped] at extents
      exact ⟨extents.1.symm, extents.2.symm⟩
    · simp only [traversalEndpoints, dir, ite_true,
        min_eq_right swapped, max_eq_left swapped] at extents
      exact ⟨extents.1.symm, extents.2.symm⟩
  have capFirst : (new 0).height = start.height ∧ (new 0).left = mirror start.start ∧
      (new 0).right = mirror head.start := by
    have entry := columnData_drawn ord inj normOk drawn 0 0 rfl
    rw [allData] at entry
    have eq : (data (new 0)) = (start.height, mirror start.start, mirror start.finish) :=
      (Option.some.inj entry).symm
    have edges := traversalExtrema (drawn.symm ▸ normOk) (new 0)
    have ends := congrArg Prod.snd eq
    change (new 0).traversalEndpoints = (mirror start.start, mirror head.start) at ends
    have le : mirror start.start ≤ mirror head.start := by dsimp [mirror, start]; omega
    rw [ends] at edges
    exact ⟨congrArg Prod.fst eq, by simpa [min_eq_left le] using edges.1.symm,
      by simpa [max_eq_right le] using edges.2.symm⟩
  have lastBound : last.finish ≤ bound := (le_max_right _ _).trans (within last lastMem)
  have enclosedStart (p : Gap w) :
      InsideTunnel (wallInterval layout.wallRank (interval.gap p)) (wallInterval layout.wallRank 0) := by
    have lowOld := low (old p).run (old p).runMem
    have pastStart := staggered.trans (pastEnds (old p))
    obtain ⟨pLeft, pRight⟩ := oldBounds p
    obtain ⟨lh, ll, lr⟩ := capFirst
    obtain ⟨pl, pr⟩ := positions p
    have beforeLow : (new (interval.gap p)).height < (new 0).height := by
      rw [(mapped p).1, lh]
      exact lowOld.trans (Nat.lt_succ_self _)
    have beforeOverlap : (new (interval.gap p)).Overlaps (new 0) := by
      unfold Overlaps
      rw [pl, pr, ll, lr]
      dsimp [mirror, start]
      omega
    exact nesting _ _ (by simpa only [new, Segment.height, gapSegment_height] using beforeLow) beforeOverlap
  have letters : interval.letters whole.get = w.get := by
    funext i
    have atI : 1 + i.val < whole.length := by rw [length]; cases finishCap <;> simp <;> omega
    have equality : whole[1 + i.val]? = some (w.get i) := by
      rw [read, Nat.add_comm 1, List.getElem?_cons_succ, List.getElem?_append_left i.isLt,
        List.getElem?_eq_getElem i.isLt]
      rfl
    exact Option.some.inj ((List.getElem?_eq_getElem atI).symm.trans equality)
  let firstCut : Fin whole.length := ⟨0, by rw [read]; simp⟩
  have firstGap : firstCut.castSucc = 0 := Fin.ext rfl
  have phase : tunnelPhase first whole.get (interval.gap 0) = first := by
    have loc : interval.gap 0 = firstCut.succ := Fin.ext rfl
    have east : whole.get firstCut = .east := by
      have wordAt := congrArg List.head? read
      rw [List.head?_eq_getElem?] at wordAt
      exact Option.some.inj ((List.getElem?_eq_getElem firstCut.isLt).symm.trans wordAt)
    rw [loc, tunnelPhase_succ, east, firstGap]
    simp [tunnelPhase_zero, Junction.switchWalls]
  have enclosingStart (p : Gap whole) (mem : p ∈ interval.columns) :
      InsideTunnel (wallInterval layout.wallRank p) (wallInterval layout.wallRank firstCut.castSucc) := by
    obtain ⟨p, rfl⟩ := interval.mem_columns.mp mem
    simpa only [firstGap] using enclosedStart p
  have result :
      ∃ out : TunnelWallOrder (tunnelPhase first whole.get (interval.gap 0)) (interval.letters whole.get),
        out.InitialPageExposed ∧ (finishCap = true → out.TerminalPageExposed) ∧
        ∀ a b : Wall w.length, out.wallRank a < out.wallRank b ↔
          layout.wallRank (interval.wall a) < layout.wallRank (interval.wall b) := by
    by_cases both : finishCap = true
    · let endCut : Fin whole.length := ⟨w.length + 1, by rw [length, both]; change w.length + 1 < w.length + 2; omega⟩
      have capLast : (new endCut.succ).height = finish.height ∧
          (new endCut.succ).left = mirror finish.finish ∧ (new endCut.succ).right = mirror last.finish := by
        have entry := columnData_drawn ord inj normOk drawn endCut.succ endCut.succ rfl
        change ((Segment.all norm).map data)[endCut.succ.val]? = _ at entry
        have finalIndex : endCut.succ.val = (w.length + 1) + 1 := rfl
        simp only [allData, both, ite_true, List.cons_append, List.nil_append, finalIndex,
          List.getElem?_cons_succ] at entry
        have len : (((Segment.all core).map data).map reflect).length = w.length + 1 := by
          rw [List.length_map, oldLength]
        rw [List.getElem?_append_right len.le, len, Nat.sub_self] at entry
        have eq : (data (new endCut.succ)) = (finish.height, mirror finish.start, mirror finish.finish) :=
          (Option.some.inj entry).symm
        have edges := traversalExtrema (drawn.symm ▸ normOk) (new endCut.succ)
        have ends := congrArg Prod.snd eq
        change (new endCut.succ).traversalEndpoints = (mirror last.finish, mirror finish.finish) at ends
        have le : mirror finish.finish ≤ mirror last.finish := by dsimp [mirror, finish]; omega
        rw [ends] at edges
        exact ⟨congrArg Prod.fst eq, by simpa [min_eq_right le] using edges.1.symm,
          by simpa [max_eq_left le] using edges.2.symm⟩
      have enclosedFinish (p : Gap w) :
          InsideTunnel (wallInterval layout.wallRank (interval.gap p)) (wallInterval layout.wallRank endCut.succ) := by
        have lowOld := low (old p).run (old p).runMem
        have highRight := pastEnds (old p)
        obtain ⟨pLeft, pRight⟩ := oldBounds p
        obtain ⟨rh, rl, rr⟩ := capLast
        obtain ⟨pl, pr⟩ := positions p
        have afterLow : (new (interval.gap p)).height < (new endCut.succ).height := by
          rw [(mapped p).1, rh]
          exact lowOld
        have afterOverlap : (new (interval.gap p)).Overlaps (new endCut.succ) := by
          unfold Overlaps
          rw [pl, pr, rl, rr]
          dsimp [mirror, finish]
          omega
        exact nesting _ _ (by simpa only [new, Segment.height, gapSegment_height] using afterLow) afterOverlap
      obtain ⟨out, initial, terminal, compares⟩ :=
        interval.exists_layout_exposed_of_enclosing_end_tunnels layout firstCut endCut rfl
          (by change 1 + w.length = w.length + 1; omega)
          enclosingStart
          (by intro q mem; obtain ⟨p, rfl⟩ := interval.mem_columns.mp mem; exact enclosedFinish p)
      exact ⟨out, initial, fun _ => terminal, compares⟩
    · let restricted := interval.restrictPartialWallOrder (TunnelInsertion.PartialWallOrder.restrict layout interval.columns)
      obtain ⟨out, comparison⟩ := restricted.complete (fun p => Finset.mem_univ p)
      have compares (a b : Wall w.length) : out.wallRank a < out.wallRank b ↔
          layout.wallRank (interval.wall a) < layout.wallRank (interval.wall b) :=
        comparison (Finset.mem_univ _) (Finset.mem_univ _)
      exact ⟨out, interval.initial_page_exposed_of_enclosing_previous layout firstCut rfl enclosingStart out compares,
        fun impossible => (both impossible).elim, compares⟩
  rw [letters, phase] at result
  obtain ⟨out, initial, terminal, compare⟩ := result
  refine ⟨out, initial, terminal, ?_⟩
  intro p q lower overlap
  have lp := (mapped p).1
  have lq := (mapped q).1
  have leveled : (new (interval.gap p)).height < (new (interval.gap q)).height := by rwa [lp, lq]
  have overlaps : (new (interval.gap p)).Overlaps (new (interval.gap q)) := by
    obtain ⟨lp, rp⟩ := positions p
    obtain ⟨lq, rq⟩ := positions q
    obtain ⟨bp, cp⟩ := oldBounds p
    obtain ⟨bq, cq⟩ := oldBounds q
    change (old p).left < (old q).right ∧ (old q).left < (old p).right at overlap
    obtain ⟨one, two⟩ := overlap
    unfold Overlaps
    rw [lp, rp, lq, rq]
    dsimp [mirror]
    constructor <;> omega
  have inner := nesting _ _ (by simpa only [new, Segment.height, gapSegment_height] using leveled) overlaps
  exact ⟨(compare (false, q) (false, p)).mpr inner.1, (compare (true, p) (true, q)).mpr inner.2⟩

/-- A path returning near its initial endpoint has a wall order
exposing both ends whenever the word with its two caps has a compatible
order. The old overlap nesting is preserved. -/
theorem exposed_orders_of_compatible_double_cap
    {head last : Run} {middle : List Run} {bound level : Nat}
    (valid : check (head :: (middle ++ [last])) = true)
    (heading : head.forward = true) (ending : last.forward = false)
    (staggered : head.start < last.finish)
    (within : ∀ r ∈ head :: (middle ++ [last]), r.right ≤ bound)
    (low : ∀ r ∈ head :: (middle ++ [last]), r.height < level)
    (clearStart : ∀ r ∈ head :: (middle ++ [last]), head.height < r.height → r.covers head.start = false)
    (clearFinish : ∀ r ∈ head :: (middle ++ [last]), last.height < r.height → r.covers last.finish = false)
    (pastEnds : ∀ s : Segment (head :: (middle ++ [last])), last.finish < s.right)
    (orders : CompatibleDrawingOrders (.east :: (word (head :: (middle ++ [last])) ++ [.west])))
    (first : Bool) :
    let w := word (head :: (middle ++ [last]))
    ∃ out : TunnelWallOrder first w.get,
      out.InitialPageExposed ∧ out.TerminalPageExposed ∧
      ∀ p q : Gap w, (Segment.ofColumn valid p).height < (Segment.ofColumn valid q).height →
        (Segment.ofColumn valid p).Overlaps (Segment.ofColumn valid q) →
        InsideTunnel (wallInterval out.wallRank p) (wallInterval out.wallRank q) := by
  obtain ⟨out, initial, terminal, nested⟩ := orders_of_compatible_return_caps
    valid heading ending staggered within low clearStart clearFinish pastEnds true orders first
  exact ⟨out, initial, terminal rfl, nested⟩

end MapFolding.RayDiagram
