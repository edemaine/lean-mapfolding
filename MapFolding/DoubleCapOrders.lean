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

namespace MapFolding.RayDiagram

open RayMatching

/-- Move just the left endpoint of a run, retaining its height and rays. -/
def Run.extendLeft (r : Run) (p : Nat) : Run :=
  r.reindex (fun t => if t = r.left then p else t) id

/-- Extending a leftmost endpoint into empty space preserves the
horizontal checks, even when two runs start at the same abscissa. -/
theorem RunConditions.extend_leftmost {pre post : List Run} {r : Run} {p : Nat}
    (valid : RunConditions (pre ++ r :: post))
    (outward : p < r.left)
    (leftmost : ∀ s ∈ pre ++ post, r.left ≤ s.left) :
    RunConditions (pre ++ r.extendLeft p :: post) := by
  let moved := r.extendLeft p
  let before := pre ++ r :: post
  let after := pre ++ moved :: post
  have rMem : r ∈ before := List.mem_append_right _ List.mem_cons_self
  have ordered := List.all_eq_true.mp valid.ordered r rMem
  have rNe := r.start_ne_finish ordered
  let move (t : Nat) := if t = r.left then p else t
  have coordinateOrder : CoordinateOrder [r] move id := by
    refine ⟨?_, fun _ _ => Iff.rfl⟩
    intro a b am bm
    have am' : a ∈ r.points := by simpa [abscissas] using am
    have bm' : b ∈ r.points := by simpa [abscissas] using bm
    have al := (r.point_between_edges ordered am').1
    have bl := (r.point_between_edges ordered bm').1
    by_cases aAt : a = r.left <;> by_cases bAt : b = r.left <;>
      simp only [move, aAt, bAt, ite_true, ite_false] <;> omega
  have geom : moved.left = p ∧ moved.right = r.right ∧ moved.marks = r.marks ∧
      moved.height = r.height := by
    have keeps : r.marks.map (fun (x,c) => (move x,c)) = r.marks := by
      conv_rhs => rw [← List.map_id r.marks]
      apply List.map_congr_left
      rintro ⟨x,c⟩ mem
      simp [move, (r.mark_inside ordered mem).1.ne.symm]
    have startLt : r.start < r.finish ∨ r.finish < r.start := lt_or_gt_of_ne rNe
    refine ⟨?_, ?_, keeps, rfl⟩
    all_goals
      rcases startLt with lt | lt
      · have near := min_eq_left lt.le
        have far := max_eq_right lt.le
        simp [moved, Run.extendLeft, Run.reindex, Run.left, Run.right, near, far, lt.ne.symm]
        have step : p < r.finish := outward.trans (by change min r.start r.finish < _; rw [near]; exact lt)
        omega
      · have near := min_eq_right lt.le
        have far := max_eq_left lt.le
        simp [moved, Run.extendLeft, Run.reindex, Run.left, Run.right, near, far, lt.ne.symm]
        have step : p < r.start := outward.trans (by change min r.start r.finish < _; rw [near]; exact lt)
        omega
  have covers (t : Nat) (within : r.left ≤ t) : moved.covers t = r.covers t := by
    simp [Run.covers, geom.1, geom.2.1, within, outward.le.trans within]
  have pointsAtLeast (s : Run) (sm : s ∈ before) : r.left ≤ s.left := by
    rcases List.mem_append.mp sm with preMem | rest
    · exact leftmost s (List.mem_append_left _ preMem)
    · rcases List.mem_cons.mp rest with rfl | postMem
      · exact le_rfl
      · exact leftmost s (List.mem_append_right _ postMem)
  have oldRun (s : Run) (sm : s ∈ after) :
      ∃ old ∈ before, old.height = s.height ∧ old.marks = s.marks ∧
        (∀ t, r.left ≤ t → s.covers t = old.covers t) ∧
        ((s = old ∧ s ∈ pre ++ post) ∨ (s = moved ∧ old = r)) := by
    rcases List.mem_append.mp sm with preMem | rest
    · exact ⟨s, List.mem_append_left _ preMem, rfl, rfl, fun _ _ => rfl,
        Or.inl ⟨rfl, List.mem_append_left _ preMem⟩⟩
    · rcases List.mem_cons.mp rest with rfl | postMem
      · exact ⟨r, rMem, rfl, geom.2.2.1.symm, covers, Or.inr ⟨rfl, rfl⟩⟩
      · exact ⟨s, List.mem_append_right _ (List.mem_cons_of_mem _ postMem), rfl, rfl, fun _ _ => rfl,
          Or.inl ⟨rfl, List.mem_append_right _ postMem⟩⟩
  have placed (s : Run) (sm : s ∈ pre ++ post) : s ∈ before ∧ s ∈ after := by
    rcases List.mem_append.mp sm with preMem | postMem
    · exact ⟨List.mem_append_left _ preMem, List.mem_append_left _ preMem⟩
    · exact ⟨List.mem_append_right _ (List.mem_cons_of_mem _ postMem),
        List.mem_append_right _ (List.mem_cons_of_mem _ postMem)⟩
  have anyCover (atX : Nat) (bound : r.left ≤ atX) (p : Nat → Bool) :
      after.any (fun s => p s.height && s.covers atX) =
        before.any (fun s => p s.height && s.covers atX) := by
    simp [before, after, covers atX bound, geom.2.2.2]
  have sameBalance {old new : Run} (lo hi : Nat) (cut : r.left ≤ lo)
      (h : new.height = old.height) (cover : ∀ t, r.left ≤ t → new.covers t = old.covers t) :
      visibleBalance after new lo hi = visibleBalance before old lo hi := by
    let net (xs : List Run) (s top : Run) :=
      balanceWhere (fun (x, _) => lo < x && x < hi && visible xs s top x) s.marks
    have equal (s t : Run) (height : s.height = t.height) (marks : s.marks = t.marks) :
        net after s new = net before t old := by
      unfold net balanceWhere
      rw [marks]
      congr 2
      apply List.filter_congr
      rintro ⟨x,c⟩ _
      by_cases inside : lo < x ∧ x < hi
      · simp only [inside.1, inside.2, decide_true, Bool.true_and, visible, height, h, cover x (cut.trans inside.1.le)]
        rw [anyCover x (cut.trans inside.1.le) (fun h => decide (t.height < h) && decide (h < old.height))]
      · by_cases loX : lo < x
        · have noHi : ¬ x < hi := fun lt => inside ⟨loX, lt⟩
          simp [loX, noHi]
        · simp [loX]
    change ((after.map (fun s => net after s new)).sum) = (before.map (fun s => net before s old)).sum
    simp only [after, before, List.map_append, List.map_cons, List.sum_append, List.sum_cons]
    have agree (rs : List Run) :
        (rs.map (fun s => net after s new)).sum = (rs.map (fun s => net before s old)).sum := by
      congr 1
      exact List.map_congr_left fun s _ => equal s s rfl rfl
    rw [agree pre, agree post, equal moved r geom.2.2.2 geom.2.2.1]
  have coverUnit (x : Nat) (atX : r.left ≤ x) :
      moved.left ≤ x ∧ x < moved.right ↔ r.left ≤ x ∧ x < r.right := by
    simp [geom.1, geom.2.1, atX, outward.le.trans atX]
  have sameConstrained {old new : Run} (a b : Nat) (left : r.left ≤ a)
      (height : new.height = old.height) :
      constrained after new a b = constrained before old a b := by
    apply Bool.eq_iff_iff.mpr
    rw [constrained_iff, constrained_iff]
    constructor
    · intro c x xa xb
      obtain ⟨s, sm, low, bounds⟩ := c x xa xb
      rcases List.mem_append.mp sm with preMem | rest
      · exact ⟨s, (placed s (List.mem_append_left _ preMem)).1, height ▸ low, bounds⟩
      · rcases List.mem_cons.mp rest with rfl | postMem
        · exact ⟨r, rMem, height ▸ low, (coverUnit x (left.trans xa)).mp bounds⟩
        · exact ⟨s, (placed s (List.mem_append_right _ postMem)).1, height ▸ low, bounds⟩
    · intro c x xa xb
      obtain ⟨s, sm, low, bounds⟩ := c x xa xb
      rcases List.mem_append.mp sm with preMem | rest
      · exact ⟨s, (placed s (List.mem_append_left _ preMem)).2, height.symm ▸ low, bounds⟩
      · rcases List.mem_cons.mp rest with rfl | postMem
        · exact ⟨moved, List.mem_append_right _ List.mem_cons_self, height.symm ▸ low,
            (coverUnit x (left.trans xa)).mpr bounds⟩
        · exact ⟨s, (placed s (List.mem_append_right _ postMem)).2, height.symm ▸ low, bounds⟩
  have movedOrdered : moved.wellOrdered = true :=
    (coordinateOrder.wellOrdered List.mem_cons_self).trans ordered
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply List.all_eq_true.mpr
    intro s sm
    obtain ⟨old, om, _, _, _, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩ := oldRun s sm
    · exact List.all_eq_true.mp valid.ordered s om
    · exact movedOrdered
  · simpa only [after, before, List.map_append, List.map_cons, Run.extendLeft, Run.reindex, id] using valid.heights
  · simp only [matchingRays, List.all_eq_true]
    intro s sm m mm t tm
    obtain ⟨os, osm, sh, marks, _, _⟩ := oldRun s sm
    obtain ⟨ot, otm, th, tMarks, cover, _⟩ := oldRun t tm
    have oldMark : m ∈ os.marks := marks.symm ▸ mm
    have xBound := (pointsAtLeast os osm).trans (os.mark_inside (List.all_eq_true.mp valid.ordered os osm) oldMark).1.le
    rw [← sh, ← th, cover _ xBound, ← tMarks]
    exact List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp valid.matched os osm)
      m oldMark) ot otm
  · simp only [balancedSegments, List.all_eq_true]
    intro s sm
    rintro ⟨a,b⟩ seg
    have transfer {old new : Run} (l u : Nat) (oldMem : old ∈ before)
        (seg : (l,u) ∈ old.segments) (left : r.left ≤ l) (height : new.height = old.height)
        (c : ∀ t, r.left ≤ t → new.covers t = old.covers t) :
        (!constrained after new l u || visibleBalance after new l u == 0) = true := by
      rw [sameConstrained l u left height, sameBalance l u left height c]
      exact List.all_eq_true.mp (List.all_eq_true.mp valid.balanced old oldMem) (l,u) seg
    obtain ⟨old, om, _, _, _, same | shifted⟩ := oldRun s sm
    · obtain ⟨rfl, _⟩ := same
      have aMem := (s.segment_endpoints_mem seg).1
      have left := (pointsAtLeast s om).trans
        (s.point_between_edges (List.all_eq_true.mp valid.ordered s om) aMem).1
      exact transfer a b om seg left rfl (fun _ _ => rfl)
    · obtain ⟨eqS, _⟩ := shifted
      subst s
      have eq : moved.segments = r.segments.map (fun (x,y) => (move x, move y)) :=
        coordinateOrder.segments List.mem_cons_self
      rw [eq] at seg
      obtain ⟨⟨l,u⟩, oldSeg, mapped⟩ := List.mem_map.mp seg
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj mapped
      have bound := (r.point_between_edges ordered (r.segment_endpoints_mem oldSeg).1).1
      have width := r.segment_lt ordered oldSeg
      have uNe : u ≠ r.left := by omega
      by_cases atLeft : l = r.left
      · have uncovered : constrained after moved (move l) (move u) = false := by
          apply Bool.eq_false_iff.mpr
          intro h
          have extent : move l = p := by simp [move, atLeft]
          have inside : p < move u := by simp [move, uNe]; omega
          obtain ⟨s, sm, lower, reaches, _⟩ := (constrained_iff ..).mp h p extent.le inside
          rcases List.mem_append.mp sm with preMem | rest
          · exact outward.not_ge ((leftmost s (List.mem_append_left _ preMem)).trans reaches)
          · rcases List.mem_cons.mp rest with rfl | postMem
            · exact (lt_irrefl _ lower).elim
            · exact outward.not_ge ((leftmost s (List.mem_append_right _ postMem)).trans reaches)
        change (!constrained after moved (move l) (move u) ||
          visibleBalance after moved (move l) (move u) == 0) = true
        simp only [uncovered, Bool.not_false, Bool.true_or]
      · simpa only [move, atLeft, uNe, ite_false] using transfer (old := r) (new := moved) l u rMem oldSeg bound rfl covers

end MapFolding.RayDiagram

namespace MapFolding.RayDiagram

open RayMatching

private theorem extendLeft_of_forward {r : Run} (heading : r.forward = true)
    (ordered : r.wellOrdered = true) (p : Nat) :
    r.extendLeft p = { r with start := p } := by
  have travel : r.start < r.finish := of_decide_eq_true heading
  have left : r.left = r.start := min_eq_left travel.le
  have keeps : ∀ m ∈ r.marks, m.1 ≠ r.start := by
    intro m mm
    exact (left ▸ (r.mark_inside ordered mm).1).ne.symm
  have mapMarks : r.marks.map (fun m => (if m.1 = r.start then p else m.1, m.2)) = r.marks := by
    conv_rhs => rw [← List.map_id r.marks]
    exact List.map_congr_left (fun m mm => by simp [keeps m mm])
  simp [Run.extendLeft, Run.reindex, left, travel.ne.symm]
  exact mapMarks

/-- Separate the endpoints of a returning path by extending its
first run into the empty strip to its left. Its word is unchanged. -/
theorem check_staggered_left_return
    {head last : Run} {middle : List Run} {line : Nat}
    (conditions : RunConditions (head :: (middle ++ [last])))
    (heading : head.forward = true) (ending : last.forward = false)
    (starts : head.start = line) (finishes : last.finish = line) (positive : 0 < line)
    (middleInside : ∀ s ∈ middle, line < s.left)
    (ends : ((head :: (middle ++ [last])).map Run.finish).Nodup)
    (marksClear : ∀ s ∈ head :: (middle ++ [last]), ∀ m ∈ s.marks,
      m.1 ∉ (head :: (middle ++ [last])).map Run.finish)
    (joinsCore : ∀ a b, (a,b) ∈ (head :: (middle ++ [last])).zip (middle ++ [last]) →
      joins (head :: (middle ++ [last])) a b = true) :
    let changed := head.extendLeft (line - 1) :: (middle ++ [last])
    check changed = true ∧ word changed = word (head :: (middle ++ [last])) := by
  let rest := middle ++ [last]
  let core := head :: rest
  let start := head.extendLeft (line - 1)
  let changed := start :: rest
  have ld : last.left = line := (min_eq_right (Nat.le_of_not_gt (of_decide_eq_false ending))).trans finishes
  have leftmost (s : Run) (mem : s ∈ rest) : line ≤ s.left := by
    rcases List.mem_append.mp mem with earlier | lastRun
    · exact (middleInside s earlier).le
    · rw [List.mem_singleton.mp lastRun, ld]
  have travel : head.start < head.finish := of_decide_eq_true heading
  have hd : head.left = line := (min_eq_left travel.le).trans starts
  have room : line - 1 < head.start := by omega
  have moved : start = {head with start := line - 1} :=
    extendLeft_of_forward heading (List.all_eq_true.mp conditions.ordered _ List.mem_cons_self) (line - 1)
  have movedDir : start.forward = true := decide_eq_true (by
    rw [show start = {head with start := line - 1} from moved]
    exact room.trans travel)
  have covered {x : Nat} (hx : line ≤ x) : start.covers x = head.covers x := by
    have newLeft : start.left = line - 1 := by
      rw [moved]
      exact min_eq_left (room.trans travel).le
    have newRight : start.right = head.finish := by
      rw [moved]
      exact max_eq_right (room.trans travel).le
    have oldRight : head.right = head.finish := max_eq_right travel.le
    simp [Run.covers, newLeft, newRight, hd, oldRight, hx, (Nat.sub_le line 1).trans hx]
  have valid : RunConditions changed :=
    conditions.extend_leftmost (pre := []) (post := rest)
      (show line - 1 < head.left from by rw [hd]; omega)
      (fun s sm => hd.symm ▸ leftmost s (by simpa only [List.nil_append] using sm))
  have fromFinish (x : Nat) (mem : x ∈ core.map Run.finish) : line ≤ x := by
    obtain ⟨s, sm, rfl⟩ := List.mem_map.mp mem
    rcases List.mem_cons.mp sm with rfl | other
    · omega
    · exact (leftmost s other).trans (min_le_right _ _)
  have joinsExtended (a b : Run) (atX : line ≤ a.finish) : joins changed a b = joins core a b := by
    have startHeight : start.height = head.height := rfl
    simp [changed, core, joins, startHeight, covered atX]
  have stations : stationAbscissas changed = (line - 1) :: core.map Run.finish := by
    simp [changed, core, stationAbscissas, moved]
  have path : RunConnections changed := by
    refine ⟨?_, ?_, ?_⟩
    · rw [stations, List.nodup_cons]
      exact ⟨fun mem => (show line - 1 < line by omega).not_ge (fromFinish _ mem), ends⟩
    · intro a b edge
      have newEdge : (a,b) ∈ (start :: rest).zip rest := edge
      cases restEq : rest with
      | nil => simp [restEq] at newEdge
      | cons next tail =>
        rw [restEq, List.zip_cons_cons, List.mem_cons] at newEdge
        rcases newEdge with same | later
        · cases same
          have old : joins core head b = true := joinsCore head b (by
            change (head,b) ∈ (head :: rest).zip rest
            simp [restEq])
          have link : joins changed start b = joins changed head b := by
            have finishEq : start.finish = head.finish := by rw [moved]
            have heightEq : start.height = head.height := rfl
            simp only [joins, finishEq, heightEq, movedDir, heading]
          rw [link, joinsExtended head b (by omega)]
          exact old
        · have ma : a ∈ rest := restEq.symm ▸ (List.of_mem_zip later).1
          rw [joinsExtended a b ((leftmost a ma).trans (min_le_right _ _))]
          exact joinsCore a b (by
            change (a,b) ∈ (head :: rest).zip rest
            rw [restEq, List.zip_cons_cons]
            exact List.mem_cons_of_mem _ later)
    · intro r rm m mm atStation
      rw [stations, List.mem_cons] at atStation
      have ⟨old, om, same⟩ : ∃ old ∈ core, r.marks = old.marks := by
        rcases List.mem_cons.mp rm with rfl | later
        · exact ⟨head, List.mem_cons_self, by simp [moved]⟩
        · exact ⟨r, List.mem_cons_of_mem _ later, rfl⟩
      have oldMark := same ▸ mm
      rcases atStation with atStart | previous
      · have low : line ≤ old.left := by
          rcases List.mem_cons.mp om with rfl | later
          · exact hd.ge
          · exact leftmost _ later
        have inside := (old.mark_inside (List.all_eq_true.mp conditions.ordered old om) oldMark).1
        omega
      · exact marksClear old om m oldMark previous
  refine ⟨path.check valid movedDir, ?_⟩
  have markSame : start.marks = head.marks := by simp [moved]
  have levelSame : start.height = head.height := rfl
  change word (start :: rest) = word (head :: rest)
  simp only [word, markSame, levelSame]

end MapFolding.RayDiagram

namespace MapFolding.RayDiagram.Segment

/-- The segment of a nonempty traversal at a word column. This also
indexes a clipped traversal with coincident initial and final endpoints. -/
def ofTraversal {runs : List Run} (nonempty : runs ≠ []) (i : Fin ((word runs).length + 1)) :
    Segment runs :=
  (all runs).get (Fin.cast (all_length nonempty).symm i)

/-- The traversal data at a word column gives its height and oriented endpoints. -/
theorem traversalData_atColumn {runs : List Run} (nonempty : runs ≠ [])
    (i : Fin ((word runs).length + 1)) :
    (runs.flatMap (fun r => (r.points.zip r.points.tail).map (r.height, ·)))[i.val]? =
      some ((ofTraversal nonempty i).height, (ofTraversal nonempty i).traversalEndpoints) := by
  have index : i.val < (all runs).length := (all_length nonempty).symm ▸ i.isLt
  rw [← all_traversalData, List.getElem?_map, List.getElem?_eq_getElem index]
  rfl

/-- Min and max recover the horizontal bounds from oriented endpoints. -/
theorem traversalEndpoints_extrema_of_ordered {runs : List Run} (ordered : runs.all Run.wellOrdered = true)
    (s : Segment runs) :
    min s.traversalEndpoints.1 s.traversalEndpoints.2 = s.left ∧
      max s.traversalEndpoints.1 s.traversalEndpoints.2 = s.right := by
  have width := (s.run.segment_lt (List.all_eq_true.mp ordered s.run s.runMem) s.segmentMem).le
  cases dir : s.run.forward <;> simp [traversalEndpoints, dir, min_eq_left width, max_eq_right width,
    min_eq_right width, max_eq_left width]

/-- Moving the initial point of a rightward first run farther left
preserves the height and right endpoint of each segment and can only
decrease its left endpoint. -/
theorem ofTraversal_move_start {head : Run} {rest : List Run} {p : Nat}
    (ordered : (head :: rest).all Run.wellOrdered = true)
    (movedOrdered : ({head with start := p} :: rest).all Run.wellOrdered = true)
    (heading : head.forward = true) (outward : p ≤ head.start)
    (i : Fin ((word (head :: rest)).length + 1)) :
    let before := ofTraversal (runs := head :: rest) (List.cons_ne_nil _ _) i
    let after := ofTraversal (runs := {head with start := p} :: rest) (List.cons_ne_nil _ _) i
    after.height = before.height ∧ after.left ≤ before.left ∧ after.right = before.right := by
  let original := head :: rest
  let moved : Run := {head with start := p}
  let updated := moved :: rest
  let before := ofTraversal (runs := original) (List.cons_ne_nil _ _) i
  let after := ofTraversal (runs := updated) (List.cons_ne_nil _ _) i
  let tailPoints := head.marks.map Prod.fst ++ [head.finish]
  obtain ⟨x, xs, shape⟩ : ∃ x xs, tailPoints = x :: xs := by
    cases h : head.marks <;> simp [tailPoints, h]
  let data (r : Run) := (r.points.zip r.points.tail).map (r.height, ·)
  let shared := ((x :: xs).zip xs).map (head.height, ·) ++ rest.flatMap data
  have originalData : original.flatMap data = (head.height, head.start, x) :: shared := by
    have points : head.points = head.start :: x :: xs := congrArg (List.cons head.start) shape
    simp only [original, List.flatMap_cons, data, points, List.tail_cons, List.zip_cons_cons,
      List.map_cons, List.cons_append, shared]
  have updatedData : updated.flatMap data = (head.height, p, x) :: shared := by
    have points : moved.points = p :: x :: xs := congrArg (List.cons p) shape
    simp only [updated, List.flatMap_cons, data, points, List.tail_cons, List.zip_cons_cons,
      List.map_cons, List.cons_append, shared]
    rfl
  have oldAt := traversalData_atColumn (runs := original) (List.cons_ne_nil _ _) i
  have newAt := traversalData_atColumn (runs := updated) (List.cons_ne_nil _ _) i
  change (original.flatMap data)[i.val]? = some (before.height, before.traversalEndpoints) at oldAt
  change (updated.flatMap data)[i.val]? = some (after.height, after.traversalEndpoints) at newAt
  rw [originalData] at oldAt
  rw [updatedData] at newAt
  have ⟨oldL, oldR⟩ := traversalEndpoints_extrema_of_ordered ordered before
  have ⟨newL, newR⟩ := traversalEndpoints_extrema_of_ordered movedOrdered after
  change after.height = before.height ∧ after.left ≤ before.left ∧ after.right = before.right
  cases index : i.val with
  | zero =>
    simp only [index, List.getElem?_cons_zero] at oldAt newAt
    have oldData := Prod.mk.inj (Option.some.inj oldAt)
    have newData := Prod.mk.inj (Option.some.inj newAt)
    rw [← oldData.2] at oldL oldR
    rw [← newData.2] at newL newR
    have rightward : head.start ≤ x := by
      have h := List.all_eq_true.mp ordered head List.mem_cons_self
      have goes := of_decide_eq_true heading
      have point : x ∈ tailPoints := shape.symm ▸ List.mem_cons_self
      rcases List.mem_append.mp point with mark | endpoint
      · obtain ⟨m, mem, atX⟩ := List.mem_map.mp mark
        have left := (head.mark_inside h mem).1
        rw [atX, Run.left, min_eq_left goes.le] at left
        exact left.le
      · exact (List.mem_singleton.mp endpoint).symm ▸ goes.le
    rw [← oldL, ← newL, ← oldR, ← newR, min_eq_left rightward,
      min_eq_left (outward.trans rightward), max_eq_right rightward, max_eq_right (outward.trans rightward)]
    exact ⟨newData.1.symm.trans oldData.1, outward, rfl⟩
  | succ j =>
    simp only [index, List.getElem?_cons_succ] at oldAt newAt
    obtain ⟨height, endpoints⟩ := Prod.mk.inj (Option.some.inj (newAt.symm.trans oldAt))
    rw [endpoints] at newL newR
    exact ⟨height, (newL.symm.trans oldL).le, newR.symm.trans oldR⟩

end MapFolding.RayDiagram.Segment

namespace MapFolding.RayDiagram

open ComponentAssembly

/-- A wall order nests the tunnels of the overlapping segments of its
traversal in the order of their heights. -/
def RespectsTraversalNesting {runs : List Run} {first : Bool}
    (layout : TunnelWallOrder first (word runs).get) (nonempty : runs ≠ []) : Prop :=
  ∀ p q : Gap (word runs),
    let sp := Segment.ofTraversal nonempty p
    let sq := Segment.ofTraversal nonempty q
    sp.height < sq.height → sp.Overlaps sq →
    InsideTunnel (wallInterval layout.wallRank p) (wallInterval layout.wallRank q)

end MapFolding.RayDiagram

namespace MapFolding.RayDiagram

open ComponentAssembly GluingCandidate RayFaceAccounting

/-- A compatible order for an indexed checked drawing respects the
nesting of its traversal segments. -/
theorem traversal_orders_of_checked {runs : List Run} (valid : check runs = true)
    (orders : CompatibleDrawingOrders (word runs)) (first : Bool) :
    ∃ (nonempty : runs ≠ []) (out : TunnelWallOrder first (word runs).get),
      RespectsTraversalNesting out nonempty := by
  obtain ⟨x, h, ord, inj, stations, drawn⟩ := exists_indexed_drawing_of_check valid
  obtain ⟨out, nested⟩ := orders x h ord inj (fun {_ _} => stations) (drawn.symm ▸ valid) first
  have nonempty : runs ≠ [] := fun empty => by simp [empty, check, simpleCenterline] at valid
  have read (p : Gap (word runs)) :
      cast (congrArg Segment drawn) (gapSegment ord inj p) = Segment.ofTraversal nonempty p := by
    rw [CeilingCut.cast_gapSegment_eq_ofColumn ord inj valid drawn p]
    change Segment.ofTraversal nonempty _ = _
    rfl
  have castHeight {left right : List Run} (eq : left = right) (p : Segment left) :
      (cast (congrArg Segment eq) p).height = p.height := by
    cases eq
    rfl
  have castOverlap {left right : List Run} (eq : left = right) (p q : Segment left) :
      (cast (congrArg Segment eq) p).Overlaps (cast (congrArg Segment eq) q) ↔ p.Overlaps q := by
    cases eq
    rfl
  refine ⟨nonempty, out, ?_⟩
  dsimp only [RespectsTraversalNesting]
  intro p q lt overlap
  apply nested p q
  · have sameHeight (i : Gap (word runs)) : h (gapRun (word runs) i) = (Segment.ofTraversal nonempty i).height := by
      exact (gapSegment_height ord inj i).symm.trans
        ((castHeight drawn (gapSegment ord inj i)).symm.trans (congrArg Segment.height (read i)))
    rwa [sameHeight p, sameHeight q]
  · change (gapSegment ord inj p).Overlaps (gapSegment ord inj q)
    apply (castOverlap drawn _ _).mp
    rwa [read, read]

/-- The initial cap exposes the entering port. The second cap also
exposes the leaving port. -/
inductive ReturnCaps where
  | none
  | initial
  | both
  deriving DecidableEq

def ReturnCaps.word (caps : ReturnCaps) (core : List Junction) : List Junction :=
  match caps with
  | .none => core
  | .initial => .east :: core
  | .both => .east :: (core ++ [.west])

def ReturnCaps.cost : ReturnCaps → Nat
  | .none => 0
  | .initial => 1
  | .both => 2

def ReturnCaps.Exposes (caps : ReturnCaps) {n : Nat} {first : Bool} {labels : Fin n → Junction}
    (layout : TunnelWallOrder first labels) : Prop :=
  (caps ≠ .none → layout.InitialPageExposed) ∧
    (caps = .both → layout.TerminalPageExposed)

/-- Stagger the initial endpoint of a return path. A compatible order
for the uncapped word preserves nesting, and a compatible capped order
also exposes its ports. -/
theorem orders_of_left_return
    {head last : Run} {middle : List Run} {line : Nat}
    (conditions : RunConditions (head :: (middle ++ [last])))
    (heading : head.forward = true) (ending : last.forward = false)
    (starts : head.start = line) (finishes : last.finish = line) (positive : 0 < line)
    (middleInside : ∀ s ∈ middle, line < s.left)
    (headLower : head.height < last.height)
    (ends : ((head :: (middle ++ [last])).map Run.finish).Nodup)
    (marksClear : ∀ s ∈ head :: (middle ++ [last]), ∀ m ∈ s.marks,
      m.1 ∉ (head :: (middle ++ [last])).map Run.finish)
    (joinsCore : ∀ a b, (a,b) ∈ (head :: (middle ++ [last])).zip (middle ++ [last]) →
      joins (head :: (middle ++ [last])) a b = true)
    (caps : ReturnCaps)
    (orders : let core := word (head :: (middle ++ [last]))
      CompatibleDrawingOrders (caps.word core))
    (first : Bool) :
    let core := head :: (middle ++ [last])
    ∃ out : TunnelWallOrder first (word core).get,
      caps.Exposes out ∧ RespectsTraversalNesting out (List.cons_ne_nil _ _) := by
  obtain ⟨valid, reads⟩ :=
    check_staggered_left_return conditions heading ending starts finishes positive middleInside
      ends marksClear joinsCore
  let start := head.extendLeft (line - 1)
  let staggered := start :: (middle ++ [last])
  let bound := (staggered.map Run.right).toFinset.sup id
  let level := ((staggered.map Run.height).toFinset.sup id) + 1
  have moved : start = {head with start := line - 1} :=
    extendLeft_of_forward heading (List.all_eq_true.mp conditions.ordered _ List.mem_cons_self) (line - 1)
  have travel : head.start < head.finish := of_decide_eq_true heading
  have positiveWidth : line - 1 < head.finish := by omega
  have oldLeft : head.left = line := (min_eq_left travel.le).trans starts
  have finalLeft : last.left = line := (min_eq_right (Nat.le_of_not_gt (of_decide_eq_false ending))).trans finishes
  have leftEdge : start.left = line - 1 := by rw [moved]; exact min_eq_left positiveWidth.le
  have startAt : start.start = line - 1 := congrArg Run.start moved
  have startDir : start.forward = true := by rw [moved]; exact decide_eq_true positiveWidth
  have low (r : Run) (mem : r ∈ staggered) : r.height < level :=
    Nat.lt_succ_of_le (Finset.le_sup (f := id) (List.mem_toFinset.mpr (List.mem_map_of_mem mem)))
  have within (r : Run) (mem : r ∈ staggered) : r.right ≤ bound :=
    Finset.le_sup (f := id) (List.mem_toFinset.mpr (List.mem_map_of_mem mem))
  have startClear (r : Run) (mem : r ∈ staggered) (above : start.height < r.height) :
      r.covers start.start = false := by
    rw [startAt]
    rcases List.mem_cons.mp mem with rfl | rest
    · exact (lt_irrefl _ above).elim
    · have le : line ≤ r.left := by
        rcases List.mem_append.mp rest with mid | final
        · exact (middleInside r mid).le
        · rw [List.mem_singleton.mp final, finalLeft]
      have miss : line - 1 < r.left := by omega
      simp [Run.covers, miss.not_ge]
  have finishClear (r : Run) (mem : r ∈ staggered) (above : last.height < r.height) :
      r.covers last.finish = false := by
    rcases List.mem_cons.mp mem with rfl | rest
    · exact (headLower.not_gt above).elim
    · rcases List.mem_append.mp rest with mid | final
      · rw [finishes]
        simp [Run.covers, (middleInside r mid).not_ge]
      · obtain rfl := List.mem_singleton.mp final
        exact (lt_irrefl _ above).elim
  have pastEnds (s : Segment staggered) : last.finish < s.right := by
    have ordered := List.all_eq_true.mp (ordered_of_check valid) s.run s.runMem
    have width := s.nonempty valid
    have lower := (s.bounds valid).1
    rw [finishes]
    rcases List.mem_cons.mp s.runMem with firstRun | rest
    · rw [firstRun, leftEdge] at lower
      obtain ⟨_, edge⟩ := Run.segment_endpoints_mem s.segmentMem
      rw [firstRun, moved] at edge
      rcases List.mem_cons.mp edge with atStart | other
      · change s.right = line - 1 at atStart
        omega
      · rcases List.mem_append.mp other with atMark | atFinish
        · obtain ⟨m, mem, atRight⟩ := List.mem_map.mp atMark
          rw [← atRight, ← oldLeft]
          exact (head.mark_inside
            (List.all_eq_true.mp conditions.ordered head List.mem_cons_self) mem).1
        · have h : s.right = head.finish := List.mem_singleton.mp atFinish
          omega
    · have le : line ≤ s.run.left := by
        rcases List.mem_append.mp rest with mid | final
        · exact (middleInside s.run mid).le
        · rw [List.mem_singleton.mp final, finalLeft]
      exact le.trans_lt (lower.trans_lt width)
  have coreOrders :
      ∃ layout : TunnelWallOrder first (word staggered).get,
        caps.Exposes layout ∧
        RespectsTraversalNesting layout (List.cons_ne_nil _ _) := by
    have staggeredRead : word staggered = word (head :: (middle ++ [last])) := reads
    have withCap (atEnd : Bool)
        (compatible : CompatibleDrawingOrders
          (.east :: (word staggered ++ if atEnd then [.west] else []))) :
        ∃ layout : TunnelWallOrder first (word staggered).get,
          layout.InitialPageExposed ∧ (atEnd = true → layout.TerminalPageExposed) ∧
          RespectsTraversalNesting layout (List.cons_ne_nil _ _) :=
      orders_of_compatible_return_caps (bound := bound) (level := level) valid startDir ending
        (by rw [startAt, finishes]; omega) within low startClear finishClear pastEnds atEnd compatible first
    cases cap : caps
    · obtain ⟨_, layout, nesting⟩ := traversal_orders_of_checked valid
        (by simpa only [cap, ReturnCaps.word, reads] using orders) first
      exact ⟨layout, ⟨fun impossible => (impossible rfl).elim, fun impossible => ReturnCaps.noConfusion impossible⟩, nesting⟩
    · obtain ⟨layout, initial, _, nesting⟩ := withCap false
        (by simpa only [cap, ReturnCaps.word, Bool.false_eq_true, ite_false, List.append_nil, staggeredRead] using orders)
      exact ⟨layout, ⟨fun _ => initial, fun impossible => ReturnCaps.noConfusion impossible⟩, nesting⟩
    · obtain ⟨layout, initial, terminal, nesting⟩ := withCap true
        (by simpa only [cap, ReturnCaps.word, ite_true, staggeredRead] using orders)
      exact ⟨layout, ⟨fun _ => initial, fun _ => terminal rfl⟩, nesting⟩
  obtain ⟨layout, exposed, nesting⟩ := coreOrders
  let widened := {head with start := line - 1} :: (middle ++ [last])
  have widenedOrder : widened.all Run.wellOrdered = true := by
    have h := ordered_of_check valid
    change staggered.all Run.wellOrdered = true at h
    simpa only [staggered, moved, widened] using h
  let HasOrder (r : Run) :=
    let runs := r :: (middle ++ [last])
    ∃ out : TunnelWallOrder first (word runs).get,
      caps.Exposes out ∧ RespectsTraversalNesting out (List.cons_ne_nil _ _)
  have beforeMove : HasOrder start := ⟨layout, exposed, nesting⟩
  have transfer : HasOrder {head with start := line - 1} := moved ▸ beforeMove
  obtain ⟨out, exposed, contains⟩ := transfer
  refine ⟨out, exposed, ?_⟩
  intro p q
  dsimp only
  intro lower overlaps
  obtain ⟨hp, lp, rp⟩ := Segment.ofTraversal_move_start conditions.ordered widenedOrder heading
    (show line - 1 ≤ head.start by omega) p
  obtain ⟨hq, lq, rq⟩ := Segment.ofTraversal_move_start conditions.ordered widenedOrder heading
    (show line - 1 ≤ head.start by omega) q
  exact contains p q (by rwa [hp, hq])
    ⟨by rw [rq]; exact lp.trans_lt overlaps.1, by rw [rp]; exact lq.trans_lt overlaps.2⟩

/-- A return path whose two endpoints coincide on the left has a
layout exposing both ends, given a compatible layout of its staggered
and capped word. The first run is the lower one at the return point. -/
theorem exposed_orders_of_left_return
    {head last : Run} {middle : List Run} {line : Nat}
    (conditions : RunConditions (head :: (middle ++ [last])))
    (heading : head.forward = true) (ending : last.forward = false)
    (starts : head.start = line) (finishes : last.finish = line) (positive : 0 < line)
    (middleInside : ∀ s ∈ middle, line < s.left)
    (headLower : head.height < last.height)
    (ends : ((head :: (middle ++ [last])).map Run.finish).Nodup)
    (marksClear : ∀ s ∈ head :: (middle ++ [last]), ∀ m ∈ s.marks,
      m.1 ∉ (head :: (middle ++ [last])).map Run.finish)
    (joinsCore : ∀ a b, (a,b) ∈ (head :: (middle ++ [last])).zip (middle ++ [last]) →
      joins (head :: (middle ++ [last])) a b = true)
    (orders : CompatibleDrawingOrders (.east :: (word (head :: (middle ++ [last])) ++ [.west])))
    (first : Bool) :
    let core := head :: (middle ++ [last])
    ∃ out : TunnelWallOrder first (word core).get,
      out.InitialPageExposed ∧ out.TerminalPageExposed ∧ RespectsTraversalNesting out (List.cons_ne_nil _ _) := by
  obtain ⟨out, exposed, nesting⟩ := orders_of_left_return conditions heading ending starts finishes positive
    middleInside headLower ends marksClear joinsCore .both orders first
  exact ⟨out, exposed.1 (by decide), exposed.2 rfl, nesting⟩

end MapFolding.RayDiagram
