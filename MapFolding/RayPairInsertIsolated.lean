import MapFolding.RayReflection
import MapFolding.RayNormalization
import MapFolding.HeightCut

/-! Insert an opposite pair of markers in one otherwise empty horizontal
window. If neither inserted marker reaches lower paper, the new gaps
are uncovered. Each old gap sees both added rays or neither, so its
visible balance is unchanged. -/

namespace MapFolding.RayDiagram

open RayMatching

/-- Two new rays in a gap of one run, indexed in geometric order. -/
structure IsolatedRayPair (runs : List Run) where
  run : Run
  member : run ∈ runs
  prefixMarks : List Mark
  suffixMarks : List Mark
  oldMarks : run.marks = prefixMarks ++ suffixMarks
  left : Nat
  right : Nat
  apart : left < right
  label : Ray

namespace IsolatedRayPair

variable {runs : List Run} (pair : IsolatedRayPair runs)

/-- The two added marks, in traversal order. -/
def marks : List Mark :=
  if pair.run.forward then [(pair.left, pair.label), (pair.right, pair.label.reflectRows)]
  else [(pair.right, pair.label.reflectRows), (pair.left, pair.label)]

/-- Replace the marks of the selected run, preserving the centerline. -/
def update (r : Run) : Run :=
  {r with marks := if r = pair.run then pair.prefixMarks ++ pair.marks ++ pair.suffixMarks else r.marks}

def diagram : List Run := runs.map pair.update

@[simp] private theorem start_update (r : Run) : (pair.update r).start = r.start := rfl
@[simp] private theorem finish_update (r : Run) : (pair.update r).finish = r.finish := rfl
@[simp] private theorem height_update (r : Run) : (pair.update r).height = r.height := rfl
@[simp] private theorem forward_update (r : Run) : (pair.update r).forward = r.forward := rfl
@[simp] private theorem left_update (r : Run) : (pair.update r).left = r.left := rfl
@[simp] private theorem right_update (r : Run) : (pair.update r).right = r.right := rfl

@[simp] private theorem covers_update (r : Run) (p : Nat) : (pair.update r).covers p = r.covers p := rfl

theorem update_of_ne {r : Run} (ne : r ≠ pair.run) : pair.update r = r := by
  cases r
  simp [update, ne]

private theorem mem_added {m : Mark} : m ∈ pair.marks ↔
    m = (pair.left, pair.label) ∨ m = (pair.right, pair.label.reflectRows) := by
  cases heading : pair.run.forward <;> simp [marks, heading, or_comm]

private theorem mem_marks_update {r : Run} {m : Mark} :
    m ∈ (pair.update r).marks ↔ m ∈ r.marks ∨ r = pair.run ∧ m ∈ pair.marks := by
  by_cases same : r = pair.run
  · subst r
    simp only [update, ite_true, List.mem_append, pair.oldMarks, true_and]
    tauto
  · simp [pair.update_of_ne same, same]

theorem old_points_update {r : Run} {p : Nat} (old : p ∈ r.points) :
    p ∈ (pair.update r).points := by
  simp only [Run.points, List.cons_append, List.mem_cons, List.mem_append, List.mem_map, List.not_mem_nil, or_false] at old ⊢
  obtain rfl | ⟨m, hm, rfl⟩ | rfl := old
  · exact Or.inl rfl
  · exact Or.inr (Or.inl ⟨m, pair.mem_marks_update.mpr (Or.inl hm), rfl⟩)
  · exact Or.inr (Or.inr rfl)

theorem new_point_or_old {r : Run} {p : Nat} (mem : p ∈ (pair.update r).points) :
    p ∈ r.points ∨ (r = pair.run ∧ (p = pair.left ∨ p = pair.right)) := by
  simp only [Run.points, List.cons_append, List.mem_cons, List.mem_append, List.mem_map, List.not_mem_nil, or_false] at mem ⊢
  obtain rfl | ⟨m, hm, rfl⟩ | rfl := mem
  · exact Or.inl (Or.inl rfl)
  · rcases pair.mem_marks_update.mp hm with old | ⟨same, new⟩
    · exact Or.inl (Or.inr (Or.inl ⟨m, old, rfl⟩))
    · rcases pair.mem_added.mp new with rfl | rfl
      · exact Or.inr ⟨same, Or.inl rfl⟩
      · exact Or.inr ⟨same, Or.inr rfl⟩
  · exact Or.inl (Or.inr (Or.inr rfl))

private theorem adjacent_of_no_point_between {ys : List Nat} (sorted : ys.Pairwise (· < ·))
    {a b : Nat} (aMem : a ∈ ys) (bMem : b ∈ ys) (ab : a < b)
    (clear : ∀ p ∈ ys, ¬ (a < p ∧ p < b)) : (a,b) ∈ ys.zip ys.tail := by
  induction ys with
  | nil => simp at aMem
  | cons c tail ih =>
    have bTail := (List.mem_cons.mp bMem).resolve_left fun eq =>
      (ab.not_ge (eq ▸ (List.mem_cons.mp aMem).elim (fun same => same.ge)
        (fun h => ((List.pairwise_cons.mp sorted).1 _ h).le)))
    rcases List.mem_cons.mp aMem with rfl | aTail
    · cases tail with
      | nil => simp at bTail
      | cons d rest =>
        rcases List.mem_cons.mp bTail with rfl | later
        · exact List.mem_cons_self
        · exact (clear d (by simp) ⟨(List.pairwise_cons.mp sorted).1 _ List.mem_cons_self,
            (List.pairwise_cons.mp (List.pairwise_cons.mp sorted).2).1 _ later⟩).elim
    · cases tail with
      | nil => simp at aTail
      | cons d rest =>
        exact List.mem_cons_of_mem _ (ih (List.pairwise_cons.mp sorted).2 aTail bTail
          (fun p hp => clear p (List.mem_cons_of_mem _ hp)))

theorem old_segment_or_new_end {r : Run}
    (oldOrder : r.wellOrdered = true) (newOrder : (pair.update r).wellOrdered = true)
    {a b : Nat} (seg : (a,b) ∈ (pair.update r).segments) :
    (a,b) ∈ r.segments ∨
      r = pair.run ∧ (a = pair.left ∨ a = pair.right ∨ b = pair.left ∨ b = pair.right) := by
  obtain ⟨aMem, bMem⟩ := Run.segment_endpoints_mem seg
  rcases pair.new_point_or_old aMem with oldA | ⟨same, newA⟩
  · rcases pair.new_point_or_old bMem with oldB | ⟨same, newB⟩
    · exact Or.inl (adjacent_of_no_point_between (r.pointsLeftToRight_increasing oldOrder)
        (Run.mem_pointsLeftToRight.mpr oldA) (Run.mem_pointsLeftToRight.mpr oldB)
        ((pair.update r).segment_lt newOrder seg)
        (fun p mem => (pair.update r).no_point_inside_segment newOrder seg
          (pair.old_points_update (Run.mem_pointsLeftToRight.mp mem))))
    · exact Or.inr ⟨same, Or.inr (Or.inr newB)⟩
  · exact Or.inr ⟨same, newA.elim Or.inl (fun eq => Or.inr (Or.inl eq))⟩

private theorem visible_update (lower upper : Run) (p : Nat) :
    visible (runs.map pair.update) (pair.update lower) (pair.update upper) p = visible runs lower upper p := by
  simp only [visible, List.any_map, Function.comp_def, height_update, covers_update]
  rfl

private theorem constrained_update (r : Run) (a b : Nat) :
    constrained pair.diagram (pair.update r) a b = constrained runs r a b := by
  apply Bool.eq_iff_iff.mpr
  simp only [constrained_iff, diagram, List.mem_map]
  constructor
  · intro cover p lo hi
    obtain ⟨_, ⟨q, mem, rfl⟩, low, left, right⟩ := cover p lo hi
    exact ⟨q, mem, low, left, right⟩
  · intro cover p lo hi
    obtain ⟨q, mem, low, left, right⟩ := cover p lo hi
    exact ⟨pair.update q, ⟨q, mem, rfl⟩, low, left, right⟩

theorem covers_pair_eq (clear : ∀ r ∈ runs, ∀ p ∈ r.points, p < pair.left ∨ pair.right < p)
    {r : Run} (mem : r ∈ runs) : r.covers pair.left = r.covers pair.right := by
  have start := clear r mem r.start (by simp [Run.points])
  have finish := clear r mem r.finish (by simp [Run.points, List.mem_append])
  have ordered := pair.apart
  have covers : (r.left ≤ pair.left ∧ pair.left ≤ r.right) ↔
      (r.left ≤ pair.right ∧ pair.right ≤ r.right) := by
    simp only [Run.left, Run.right, Nat.min_def, Nat.max_def]
    split_ifs <;> omega
  apply Bool.eq_iff_iff.mpr
  change (decide (r.left ≤ pair.left) && decide (pair.left ≤ r.right)) = true ↔
    (decide (r.left ≤ pair.right) && decide (pair.right ≤ r.right)) = true
  simpa only [Bool.and_eq_true, decide_eq_true_eq] using covers

theorem visible_at_pair_eq (clear : ∀ r ∈ runs, ∀ p ∈ r.points, p < pair.left ∨ pair.right < p)
    {r : Run} (mem : r ∈ runs) :
    visible runs pair.run r pair.left = visible runs pair.run r pair.right := by
  unfold visible
  rw [pair.covers_pair_eq clear mem]
  have same : (runs.any fun q => pair.run.height < q.height && q.height < r.height && q.covers pair.left) =
      (runs.any fun q => pair.run.height < q.height && q.height < r.height && q.covers pair.right) := by
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true]
    constructor <;> rintro ⟨q, hq, hits⟩ <;> refine ⟨q, hq, ?_⟩
    · rwa [← pair.covers_pair_eq clear hq]
    · rwa [pair.covers_pair_eq clear hq]
  rw [same]

theorem balanceWhere_append (selected : Mark → Bool) (xs ys : List Mark) :
    balanceWhere selected (xs ++ ys) = balanceWhere selected xs + balanceWhere selected ys := by
  simp [balanceWhere, List.filter_append, List.map_append, balance_append]

theorem pair_balance (selected : Mark → Bool)
    (same : selected (pair.left, pair.label) = selected (pair.right, pair.label.reflectRows)) :
    balanceWhere selected pair.marks = 0 := by
  cases f : pair.run.forward <;> cases take : selected (pair.right, pair.label.reflectRows) <;>
    simp [balanceWhere, marks, f, same, take, balance]

private theorem balance_update_of_old_segment (clear : ∀ r ∈ runs, ∀ p ∈ r.points, p < pair.left ∨ pair.right < p)
    {r : Run} (mem : r ∈ runs) {a b : Nat} (old : (a,b) ∈ r.segments) :
    visibleBalance pair.diagram (pair.update r) a b = visibleBalance runs r a b := by
  unfold visibleBalance
  simp only [diagram, List.map_map, Function.comp_def, pair.visible_update]
  congr 1
  apply List.map_congr_left
  intro q _
  by_cases same : q = pair.run
  · subst q
    let selected (m : Mark) := a < m.1 && m.1 < b && visible runs pair.run r m.1
    change balanceWhere selected (pair.update pair.run).marks = balanceWhere selected pair.run.marks
    have eqLeft : (a < pair.left) ↔ a < pair.right := by
      have out := clear r mem a (Run.segment_endpoints_mem old).1
      have bound := pair.apart
      omega
    have eqRight : (pair.left < b) ↔ pair.right < b := by
      have out := clear r mem b (Run.segment_endpoints_mem old).2
      have bound := pair.apart
      omega
    have picks : selected (pair.left, pair.label) = selected (pair.right, pair.label.reflectRows) := by
      simp only [selected, eqLeft, eqRight, pair.visible_at_pair_eq clear mem]
    simp only [update, ite_true, pair.oldMarks, balanceWhere_append, pair.pair_balance selected picks,
      Int.add_zero]
  · rw [pair.update_of_ne same]

theorem not_constrained_of_exposed_end {rs : List Run} {r : Run} {a b p : Nat}
    (width : a < b) (endpt : p = a ∨ p = b)
    (exposed : ∀ s ∈ rs, s.height < r.height → s.covers p = false) :
    constrained rs r a b = false := by
  apply Bool.eq_false_iff.mpr
  intro checked
  have coverage := (constrained_iff _ _ _ _).mp checked
  rcases endpt with eq | eq
  · subst p
    obtain ⟨s, hs, low, left, right⟩ := coverage a le_rfl width
    have covers : s.covers a = true := by simp [Run.covers, left, right.le]
    exact Bool.false_ne_true ((exposed s hs low).symm.trans covers)
  · subst p
    obtain ⟨s, hs, low, left, right⟩ := coverage (b - 1) (by omega) (by omega)
    have covers : s.covers b = true := by
      simp [Run.covers, show s.left ≤ b by omega, show b ≤ s.right by omega]
    exact Bool.false_ne_true ((exposed s hs low).symm.trans covers)

private theorem stations_update : stationAbscissas pair.diagram = stationAbscissas runs := by
  simp only [stationAbscissas, diagram, List.head?_map, Option.map_map, List.map_map,
    Function.comp_def, start_update, finish_update]

theorem station_mem_old_points {p : Nat} (mem : p ∈ stationAbscissas runs) :
    ∃ r ∈ runs, p ∈ r.points := by
  rcases runs with _ | ⟨head, tail⟩
  · simp [stationAbscissas] at mem
  · simp only [stationAbscissas, List.head?_cons, Option.map_some, Option.toList_some,
      List.singleton_append, List.mem_cons, List.map_cons, List.mem_map] at mem
    rcases mem with rfl | rfl | ⟨r, hr, rfl⟩
    · exact ⟨head, List.mem_cons_self, by simp [Run.points]⟩
    · exact ⟨head, List.mem_cons_self, by simp [Run.points, List.mem_append]⟩
    · exact ⟨r, List.mem_cons_of_mem _ hr, by simp [Run.points, List.mem_append]⟩

private theorem joins_update (r s : Run) :
    joins pair.diagram (pair.update r) (pair.update s) = joins runs r s := by
  simp only [joins, diagram, start_update, finish_update, forward_update, height_update,
    covers_update, List.all_map, Function.comp_def]
  rfl

private theorem connections_update_of_fresh (checked : check runs = true)
    (freshLeft : pair.left ∉ stationAbscissas runs) (freshRight : pair.right ∉ stationAbscissas runs) :
    RunConnections pair.diagram := by
  have old := RunConnections.of_check checked
  refine ⟨pair.stations_update ▸ old.stations, ?_, ?_⟩
  · intro a b mem
    unfold diagram at mem
    rw [← List.map_tail, List.zip_map] at mem
    obtain ⟨⟨p, q⟩, inPair, eq⟩ := List.mem_map.mp mem
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    rw [pair.joins_update]
    exact old.connectors p q inPair
  · intro r hr m hm
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hr
    rw [pair.stations_update]
    rcases pair.mem_marks_update.mp hm with kept | ⟨_, added⟩
    · exact old.marks q hq m kept
    · rcases pair.mem_added.mp added with rfl | rfl
      · exact freshLeft
      · exact freshRight

private theorem connections_update (checked : check runs = true)
    (clear : ∀ r ∈ runs, ∀ p ∈ r.points, p < pair.left ∨ pair.right < p) :
    RunConnections pair.diagram := by
  apply pair.connections_update_of_fresh checked
  · intro station
    obtain ⟨u, hu, point⟩ := station_mem_old_points station
    have forbidden := clear u hu _ point
    have apart := pair.apart
    omega
  · intro station
    obtain ⟨u, hu, point⟩ := station_mem_old_points station
    have forbidden := clear u hu _ point
    have apart := pair.apart
    omega

private theorem no_lower_cover_both
    (clear : ∀ r ∈ runs, ∀ p ∈ r.points, p < pair.left ∨ pair.right < p)
    (exposed : ∀ r ∈ runs, r.height < pair.run.height → r.covers pair.left = false)
    {q : Run} (mem : q ∈ runs) (low : q.height < pair.run.height) :
    q.covers pair.left = false ∧ q.covers pair.right = false :=
  ⟨exposed q mem low, (pair.covers_pair_eq clear mem).symm.trans (exposed q mem low)⟩

/-- A pair of opposite rays inserted in a window with no old word point
preserves validity if the new marks are ordered and no lower run reaches
the window on their run. -/
theorem check_insert (checked : check runs = true)
    (ordered : (pair.update pair.run).wellOrdered = true)
    (clear : ∀ r ∈ runs, ∀ p ∈ r.points, p < pair.left ∨ pair.right < p)
    (exposed : ∀ r ∈ runs, r.height < pair.run.height → r.covers pair.left = false) :
    check pair.diagram = true := by
  have old := RunConditions.of_check checked
  have oldHeading : (runs.head?.map Run.forward).getD false = true := by
    have geometry := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp checked).1).1
    simp only [simpleCenterline, Bool.and_eq_true] at geometry
    exact geometry.1.1.1.1.1.2
  refine (pair.connections_update checked clear).check ⟨?_, ?_, ?_, ?_⟩ ?_
  · apply List.all_eq_true.mpr
    intro r hr
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hr
    by_cases same : q = pair.run
    · exact same.symm ▸ ordered
    · rw [pair.update_of_ne same]
      exact List.all_eq_true.mp old.ordered q hq
  · simpa only [diagram, List.map_map, Function.comp_def, height_update] using old.heights
  · simp only [matchingRays, diagram, List.all_map, Function.comp_def, List.all_eq_true]
    intro r hr m hm q hq
    change (if decide (q.height < r.height) && q.covers m.1 then
      (pair.update q).marks.contains m else true) = true
    cases hits : decide (q.height < r.height) && q.covers m.1
    · simp only [Bool.false_eq_true, ite_false]
    · obtain ⟨low, covers⟩ := Bool.and_eq_true_iff.mp hits
      have below := of_decide_eq_true low
      have kept : m ∈ q.marks := by
        rcases pair.mem_marks_update.mp hm with mem | ⟨rfl, new⟩
        · exact match_of_matchingRays old.matched hr hq mem below covers
        · have free := pair.no_lower_cover_both clear exposed hq below
          have impossible : q.covers m.1 = false := by
            rcases pair.mem_added.mp new with rfl | rfl
            · exact free.1
            · exact free.2
          exact Bool.false_ne_true (impossible.symm.trans covers) |>.elim
      simp [pair.mem_marks_update.mpr (Or.inl kept)]
  · apply List.all_eq_true.mpr
    intro r hr
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hr
    have qOrdered := List.all_eq_true.mp old.ordered q hq
    have updated : (pair.update q).wellOrdered = true := by
      by_cases same : q = pair.run
      · exact same.symm ▸ ordered
      · simpa only [pair.update_of_ne same] using qOrdered
    apply List.all_eq_true.mpr
    rintro ⟨a, b⟩ seg
    change (!constrained pair.diagram (pair.update q) a b ||
      visibleBalance pair.diagram (pair.update q) a b == 0) = true
    rw [pair.constrained_update]
    rcases pair.old_segment_or_new_end qOrdered updated seg with kept | ⟨rfl, new⟩
    · rw [pair.balance_update_of_old_segment clear hq kept]
      exact List.all_eq_true.mp (List.all_eq_true.mp old.balanced q hq) (a,b) kept
    · have unexposed (p : Nat) (atPair : p = pair.left ∨ p = pair.right)
          (s : Run) (hs : s ∈ runs) (below : s.height < pair.run.height) : s.covers p = false := by
        obtain ⟨left, right⟩ := pair.no_lower_cover_both clear exposed hs below
        rcases atPair with rfl | rfl <;> assumption
      have width := (pair.update pair.run).segment_lt updated seg
      have no : constrained runs pair.run a b = false := by
        rcases new with firstLeft | firstRight | lastLeft | lastRight
        · exact not_constrained_of_exposed_end width (Or.inl firstLeft.symm) (unexposed _ (Or.inl rfl))
        · exact not_constrained_of_exposed_end width (Or.inl firstRight.symm) (unexposed _ (Or.inr rfl))
        · exact not_constrained_of_exposed_end width (Or.inr lastLeft.symm) (unexposed _ (Or.inl rfl))
        · exact not_constrained_of_exposed_end width (Or.inr lastRight.symm) (unexposed _ (Or.inr rfl))
      simp [no]
  · simpa only [diagram, List.head?_map, Option.map_map, Function.comp_def, forward_update] using oldHeading



theorem point_order_update (checked : check runs = true)
    (before : ∀ p ∈ pair.run.start :: pair.prefixMarks.map Prod.fst,
      if pair.run.forward then p < pair.left else pair.right < p)
    (after : ∀ p ∈ pair.suffixMarks.map Prod.fst ++ [pair.run.finish],
      if pair.run.forward then pair.right < p else p < pair.left) :
    (pair.update pair.run).wellOrdered = true := by
  let initial := pair.run.start :: pair.prefixMarks.map Prod.fst
  let final := pair.suffixMarks.map Prod.fst ++ [pair.run.finish]
  let middle := pair.marks.map Prod.fst
  let travels (a b : Nat) := if pair.run.forward then a < b else b < a
  have oldPoints : pair.run.points = initial ++ final := by
    simp [initial, final, Run.points, pair.oldMarks, List.map_append, List.append_assoc]
  have newPoints : (pair.update pair.run).points = initial ++ middle ++ final := by
    simp [initial, middle, final, update, Run.points, List.map_append, List.append_assoc]
  have old : pair.run.points.Pairwise travels := by
    have increasing := pair.run.pointsLeftToRight_increasing
      (List.all_eq_true.mp (ordered_of_check checked) pair.run pair.member)
    cases heading : pair.run.forward
    · simpa only [Run.pointsLeftToRight, travels, heading, Bool.false_eq_true, ite_false,
        List.pairwise_reverse] using increasing
    · simpa only [Run.pointsLeftToRight, travels, heading, ite_true] using increasing
  obtain ⟨orderedInitial, orderedFinal, consistent⟩ := List.pairwise_append.mp (oldPoints ▸ old)
  have middleOrder : middle.Pairwise travels := by
    cases heading : pair.run.forward <;> simp [middle, marks, heading, travels, pair.apart]
  have amid (p : Nat) (hp : p ∈ initial) (q : Nat) (hq : q ∈ middle) : travels p q := by
    have bound := before p hp
    have split : q = pair.left ∨ q = pair.right := by
      cases heading : pair.run.forward <;> simp [middle, marks, heading, or_comm] at hq <;> exact hq
    have apart := pair.apart
    cases heading : pair.run.forward <;> simp [travels, heading] at bound ⊢ <;> omega
  have afterward (p : Nat) (hp : p ∈ middle) (q : Nat) (hq : q ∈ final) : travels p q := by
    have bound := after q hq
    have split : p = pair.left ∨ p = pair.right := by
      cases heading : pair.run.forward <;> simp [middle, marks, heading, or_comm] at hp <;> exact hp
    have apart := pair.apart
    cases heading : pair.run.forward <;> simp [travels, heading] at bound ⊢ <;> omega
  have sorted : (initial ++ middle ++ final).Pairwise travels :=
    List.pairwise_append.mpr ⟨List.pairwise_append.mpr ⟨orderedInitial, middleOrder, amid⟩,
      orderedFinal, fun p hp q hq => (List.mem_append.mp hp).elim
        (fun hi => consistent p hi q hq) (fun hm => afterward p hm q hq)⟩
  unfold Run.wellOrdered
  simp only [newPoints, forward_update, List.all_eq_true]
  intro p adjacent
  have comparison : travels p.1 p.2 := rel_of_adjacent sorted adjacent
  change (if pair.run.forward = true then decide (p.1 < p.2) else decide (p.2 < p.1)) = true
  by_cases heading : pair.run.forward = true <;> simpa [travels, heading] using comparison

/-- Placing the opposite pair strictly between the preceding and
following points of a run preserves the full check when the window
is otherwise empty and the new rays reach no lower run. -/
theorem check_insert_between (checked : check runs = true)
    (before : ∀ p ∈ pair.run.start :: pair.prefixMarks.map Prod.fst,
      if pair.run.forward then p < pair.left else pair.right < p)
    (after : ∀ p ∈ pair.suffixMarks.map Prod.fst ++ [pair.run.finish],
      if pair.run.forward then pair.right < p else p < pair.left)
    (clear : ∀ r ∈ runs, ∀ p ∈ r.points, p < pair.left ∨ pair.right < p)
    (exposed : ∀ r ∈ runs, r.height < pair.run.height → r.covers pair.left = false) :
    check pair.diagram = true :=
  pair.check_insert checked (pair.point_order_update checked before after) clear exposed

/-- When the inserted pair is on the highest run, only its own matching
and split balances have to be checked. Both aligned lines then become
separators. -/
theorem check_insert_on_highest (checked : check runs = true)
    (highest : ∀ r ∈ runs, r ≠ pair.run → r.height < pair.run.height)
    (before : ∀ p ∈ pair.run.start :: pair.prefixMarks.map Prod.fst,
      if pair.run.forward then p < pair.left else pair.right < p)
    (after : ∀ p ∈ pair.suffixMarks.map Prod.fst ++ [pair.run.finish],
      if pair.run.forward then pair.right < p else p < pair.left)
    (freshLeft : pair.left ∉ stationAbscissas runs) (freshRight : pair.right ∉ stationAbscissas runs)
    (aligned : ∀ r ∈ runs, r ≠ pair.run → ∀ m ∈ pair.marks, r.covers m.1 = true → m ∈ r.marks)
    (balanced : ∀ a b, (a, b) ∈ (pair.update pair.run).segments →
      visibleBalance runs pair.run a b = 0) :
    check pair.diagram = true ∧ IsSeparator pair.diagram pair.left ∧ IsSeparator pair.diagram pair.right := by
  obtain ⟨pre, post, read⟩ := List.append_of_mem pair.member
  have different (r : Run) (rm : r ∈ pre ++ post) : r ≠ pair.run := by
    have nodup := (heights_nodup_of_check checked).of_map Run.height
    rw [read, List.nodup_append, List.nodup_cons] at nodup
    rcases List.mem_append.mp rm with before | after
    · exact nodup.2.2 r before pair.run List.mem_cons_self
    · exact fun eq => nodup.2.1.1 (eq ▸ after)
  have source (r : Run) (rm : r ∈ pre ++ post) : r ∈ runs := by
    rw [read]
    rcases List.mem_append.mp rm with left | right
    · exact List.mem_append_left _ left
    · exact List.mem_append_right _ (List.mem_cons_of_mem _ right)
  have higher (r : Run) (rm : r ∈ pre ++ post) : r.height < pair.run.height :=
    highest r (source r rm) (different r rm)
  have beforeMap : pre.map pair.update = pre := by
    conv_rhs => rw [← List.map_id pre]
    apply List.map_congr_left
    intro r rm
    exact pair.update_of_ne (different r (List.mem_append_left post rm))
  have afterMap : post.map pair.update = post := by
    conv_rhs => rw [← List.map_id post]
    apply List.map_congr_left
    intro r rm
    exact pair.update_of_ne (different r (List.mem_append_right pre rm))
  have drawn : pair.diagram = pre ++ pair.update pair.run :: post := by
    simp only [diagram, read, List.map_append, List.map_cons, beforeMap, afterMap]
  have old := RunConditions.of_check checked
  have lower := ((RunConditions.insert_highest_iff higher).mp (read ▸ old)).1
  have drop : belowHeight runs pair.run.height = pre ++ post := by
    rw [congrArg (fun rs => belowHeight rs pair.run.height) read]
    simp only [belowHeight, List.filter_append, List.filter_cons, lt_irrefl, decide_false, Bool.false_eq_true, ite_false]
    rw [List.filter_eq_self.mpr (fun r rm => decide_eq_true (higher r (List.mem_append_left post rm))),
      List.filter_eq_self.mpr (fun r rm => decide_eq_true (higher r (List.mem_append_right pre rm)))]
  have top : ChecksAgainst (pair.update pair.run) (pre ++ post) := by
    refine ⟨pair.point_order_update checked before after, ?_, ?_⟩
    · intro m mm r rm covers
      rcases pair.mem_marks_update.mp mm with mem | ⟨_, new⟩
      · exact match_of_matchingRays old.matched pair.member (source r rm) mem (higher r rm) covers
      · exact aligned r (source r rm) (different r rm) m new covers
    · intro a b seg _
      change visibleBalance (pre ++ post) pair.run a b = 0
      rw [← drop, visibleBalance_belowHeight le_rfl]
      exact balanced a b seg
  have conditions : RunConditions pair.diagram := by
    rw [drawn]
    exact (RunConditions.insert_highest_iff (top := pair.update pair.run) higher).mpr ⟨lower, top⟩
  have geometry := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp checked).1).1
  simp only [simpleCenterline, Bool.and_eq_true] at geometry
  have heading : (pair.diagram.head?.map Run.forward).getD false = true := by
    simpa only [diagram, List.head?_map, Option.map_map, Function.comp_def, forward_update] using geometry.1.1.1.1.1.2
  have path := pair.connections_update_of_fresh checked freshLeft freshRight
  have separate (m : Mark) (mem : m ∈ pair.marks) : IsSeparator pair.diagram m.1 := by
    intro r rm a b gap inner
    obtain ⟨s, sm, rfl⟩ := List.mem_map.mp rm
    have ord := List.all_eq_true.mp conditions.ordered (pair.update s) (List.mem_map_of_mem sm)
    have point : m.1 ∈ (pair.update s).points := by
      have hasMark : m ∈ (pair.update s).marks := by
        by_cases same : s = pair.run
        · exact pair.mem_marks_update.mpr (Or.inr ⟨same, mem⟩)
        have ⟨lo, hi⟩ := Run.segment_endpoints_mem gap
        have cover : s.covers m.1 = true := by
          rw [← covers_update pair s]
          change (decide ((pair.update s).left ≤ m.1) && decide (m.1 ≤ (pair.update s).right)) = true
          exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true (((pair.update s).point_between_edges ord lo).1.trans inner.1.le),
            decide_eq_true (inner.2.le.trans ((pair.update s).point_between_edges ord hi).2)⟩
        exact pair.mem_marks_update.mpr (Or.inl (aligned s sm same m mem cover))
      exact by simp [Run.points, List.mem_map.mpr ⟨m, hasMark, rfl⟩]
    exact (pair.update s).no_point_inside_segment ord gap point inner
  exact ⟨path.check conditions heading, separate _ (pair.mem_added.mpr (Or.inl rfl)),
    separate _ (pair.mem_added.mpr (Or.inr rfl))⟩

private theorem points_sublist_update (r : Run) :
    List.Sublist r.points (pair.update r).points := by
  by_cases same : r = pair.run
  · subst r
    have kept : List.Sublist pair.run.marks (pair.update pair.run).marks := by
      simp only [update, ite_true, pair.oldMarks, List.append_assoc]
      exact (List.sublist_append_right _ _).append_left _
    simpa only [Run.points, List.cons_append, start_update, finish_update] using
      ((kept.map Prod.fst).append_right [pair.run.finish]).cons_cons pair.run.start
  · rw [pair.update_of_ne same]

private theorem ordered_of_update {r : Run} (ordered : (pair.update r).wellOrdered = true) :
    r.wellOrdered = true := by
  have updateSorted := (pair.update r).pointsLeftToRight_increasing ordered
  have sorted : (pair.update r).points.Pairwise
      (fun a b => if r.forward then a < b else b < a) := by
    cases heading : r.forward <;>
      simpa [Run.pointsLeftToRight, forward_update, heading, List.pairwise_reverse] using updateSorted
  apply List.all_eq_true.mpr
  intro p mem
  cases p with
  | mk a b =>
    have orderedPair := rel_of_adjacent (sorted.sublist (pair.points_sublist_update r)) mem
    cases heading : r.forward <;> simpa [heading] using orderedPair

theorem point_of_mark {r : Run} {m : Mark} (mem : m ∈ r.marks) : m.1 ∈ r.points :=
  List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_map_of_mem mem))

private theorem exposed_of_checked_update (checked : check pair.diagram = true)
    (clear : ∀ r ∈ runs, ∀ p ∈ r.points, p < pair.left ∨ pair.right < p) :
    ∀ r ∈ runs, r.height < pair.run.height → r.covers pair.left = false := by
  intro r mem below
  apply Bool.eq_false_iff.mpr
  intro cover
  have mark : (pair.left, pair.label) ∈ (pair.update pair.run).marks :=
    pair.mem_marks_update.mpr (Or.inr ⟨rfl, pair.mem_added.mpr (Or.inl rfl)⟩)
  have hit := match_of_check checked (List.mem_map_of_mem pair.member) (List.mem_map_of_mem mem)
    mark below cover
  have different : r ≠ pair.run := fun eq => (eq ▸ below).false
  rw [pair.update_of_ne different] at hit
  have point : pair.left ∈ r.points := point_of_mark hit
  have forbid := clear r mem pair.left point
  have apart := pair.apart
  omega

private theorem constrained_segment_survives (checked : check pair.diagram = true)
    (clear : ∀ r ∈ runs, ∀ p ∈ r.points, p < pair.left ∨ pair.right < p)
    {r : Run} (mem : r ∈ runs) {a b : Nat} (seg : (a,b) ∈ r.segments)
    (covered : constrained runs r a b = true) : (a,b) ∈ (pair.update r).segments := by
  have valid := List.all_eq_true.mp (ordered_of_check checked) (pair.update r) (List.mem_map_of_mem mem)
  have ⟨startMem, finishMem⟩ := Run.segment_endpoints_mem seg
  apply adjacent_of_no_point_between ((pair.update r).pointsLeftToRight_increasing valid)
    (Run.mem_pointsLeftToRight.mpr (pair.old_points_update startMem))
    (Run.mem_pointsLeftToRight.mpr (pair.old_points_update finishMem))
    (r.segment_lt (pair.ordered_of_update valid) seg)
  intro p hp contained
  rcases pair.new_point_or_old (Run.mem_pointsLeftToRight.mp hp) with old | ⟨rfl, added⟩
  · exact r.no_point_inside_segment (pair.ordered_of_update valid) seg old contained
  · obtain ⟨s, hs, low, le, lt⟩ := (constrained_iff runs pair.run a b).mp covered p contained.1.le contained.2
    have hit : s.covers p = true := by simp [Run.covers, le, lt.le]
    have free := pair.no_lower_cover_both clear (pair.exposed_of_checked_update checked clear) hs low
    rcases added with rfl | rfl
    · exact Bool.false_ne_true (free.1.symm.trans hit)
    · exact Bool.false_ne_true (free.2.symm.trans hit)

private theorem connections_delete (checked : check pair.diagram = true) : RunConnections runs := by
  have valid := RunConnections.of_check checked
  refine ⟨pair.stations_update ▸ valid.stations, ?_, ?_⟩
  · intro r s mem
    have connected : (pair.update r, pair.update s) ∈ pair.diagram.zip pair.diagram.tail := by
      rw [diagram, ← List.map_tail, List.zip_map]
      exact List.mem_map_of_mem mem
    rw [← pair.joins_update]
    exact valid.connectors _ _ connected
  · intro r mem m mark
    rw [← pair.stations_update]
    exact valid.marks _ (List.mem_map_of_mem mem) _ (pair.mem_marks_update.mpr (Or.inl mark))

/-- Deleting two opposite rays in an otherwise clear window preserves
diagram validity. Any old covered segment remains a segment after
insertion, because the added markers have no matching lower markers. -/
theorem check_delete (checked : check pair.diagram = true)
    (clear : ∀ r ∈ runs, ∀ p ∈ r.points, p < pair.left ∨ pair.right < p) :
    check runs = true := by
  have valid := RunConditions.of_check checked
  have heading : (pair.diagram.head?.map Run.forward).getD false = true := by
    have geometry := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp checked).1).1
    simp only [simpleCenterline, Bool.and_eq_true] at geometry
    exact geometry.1.1.1.1.1.2
  refine (pair.connections_delete checked).check ⟨?_, ?_, ?_, ?_⟩ ?_
  · exact List.all_eq_true.mpr fun r mem =>
      pair.ordered_of_update (List.all_eq_true.mp valid.ordered _ (List.mem_map_of_mem mem))
  · simpa only [diagram, List.map_map, Function.comp_def, height_update] using valid.heights
  · simp only [matchingRays, List.all_eq_true]
    intro r mem m mark s smem
    by_cases hits : decide (s.height < r.height) && s.covers m.1
    · have whereHit := Bool.and_eq_true_iff.mp hits
      have hit := match_of_check checked (List.mem_map_of_mem mem) (List.mem_map_of_mem smem)
        (pair.mem_marks_update.mpr (Or.inl mark)) (of_decide_eq_true whereHit.1) whereHit.2
      have old : m ∈ s.marks := by
        rcases pair.mem_marks_update.mp hit with old | ⟨_, added⟩
        · exact old
        · have loc : m.1 ∈ r.points := point_of_mark mark
          have forbid := clear r mem m.1 loc
          have apart := pair.apart
          rcases pair.mem_added.mp added with rfl | rfl <;> simp at forbid <;> omega
      simp [hits, old]
    · simp [hits]
  · apply List.all_eq_true.mpr
    intro r mem
    apply List.all_eq_true.mpr
    rintro ⟨a,b⟩ seg
    change (!constrained runs r a b || visibleBalance runs r a b == 0) = true
    cases covered : constrained runs r a b
    · simp
    · have kept := pair.constrained_segment_survives checked clear mem seg covered
      have balance := List.all_eq_true.mp (List.all_eq_true.mp valid.balanced (pair.update r)
        (List.mem_map_of_mem mem)) (a,b) kept
      change (!constrained pair.diagram (pair.update r) a b ||
        visibleBalance pair.diagram (pair.update r) a b == 0) = true at balance
      rwa [pair.constrained_update, pair.balance_update_of_old_segment clear mem seg, covered] at balance
  · simpa only [diagram, List.head?_map, Option.map_map, Function.comp_def, forward_update] using heading

/-- Read the compass letters of the markers in traversal order. -/
def markWord (marks : List Mark) : List Junction :=
  marks.map (fun (_, label) => if label = .north then .north else .south)

/-- The next connector letter, or the empty word after the last run. -/
def nextTurn (r : Run) (tail : List Run) : List Junction :=
  match tail with
  | [] => []
  | next :: _ => [if next.height < r.height then .east else .west]

theorem word_cons (r : Run) (tail : List Run) :
    word (r :: tail) = markWord r.marks ++ nextTurn r tail ++ word tail := rfl

/-- Split a diagram word at the markers of a specified run. -/
theorem word_through_run (before : List Run) (r : Run) (after : List Run) :
    word (before ++ r :: after) =
      word (before ++ [{r with marks := []}]) ++ markWord r.marks ++
        nextTurn r after ++ word after := by
  induction before with
  | nil => simp [word_cons, word, nextTurn, markWord]
  | cons p past ih =>
    change word (p :: (past ++ r :: after)) =
      word (p :: (past ++ [{r with marks := []}])) ++ markWord r.marks ++ nextTurn r after ++ word after
    have turnEq : nextTurn p (past ++ r :: after) = nextTurn p (past ++ [{r with marks := []}]) := by
      cases past <;> rfl
    rw [word_cons, ih, word_cons, turnEq]
    simp only [List.append_assoc]

/-- In the compass word, insertion keeps the letters before and after
the selected mark-list split and adds the two ray labels at that split. -/
theorem word_insert_at (checked : check runs = true) {before after : List Run}
    (atRun : runs = before ++ pair.run :: after) :
    let lead := word (before ++ [{pair.run with marks := []}]) ++ markWord pair.prefixMarks
    let tail := markWord pair.suffixMarks ++ nextTurn pair.run after ++ word after
    word runs = lead ++ tail ∧ word pair.diagram = lead ++ markWord pair.marks ++ tail := by
  let lead := word (before ++ [{pair.run with marks := []}]) ++ markWord pair.prefixMarks
  let tail := markWord pair.suffixMarks ++ nextTurn pair.run after ++ word after
  have distinct := (heights_nodup_of_check checked).of_map _
  rw [atRun] at distinct
  have noBefore (r : Run) (mem : r ∈ before) : r ≠ pair.run :=
    (List.nodup_append.mp distinct).2.2 r mem pair.run List.mem_cons_self
  have noAfter : pair.run ∉ after := (List.nodup_cons.mp (List.nodup_append.mp distinct).2.1).1
  have unchanged (rs : List Run) (absent : ∀ r ∈ rs, r ≠ pair.run) : rs.map pair.update = rs := by
    calc
      rs.map pair.update = rs.map id := List.map_congr_left fun r hr => pair.update_of_ne (absent r hr)
      _ = rs := List.map_id rs
  have updateDiagram : pair.diagram = before ++ pair.update pair.run :: after := by
    simp only [diagram, atRun, List.map_append, List.map_cons, unchanged before noBefore,
      unchanged after (fun r mem eq => noAfter (eq ▸ mem))]
  refine ⟨?_, ?_⟩
  · change word runs = lead ++ tail
    rw [atRun, word_through_run]
    simp only [lead, tail, pair.oldMarks, markWord, List.map_append, List.append_assoc]
  · change word pair.diagram = lead ++ markWord pair.marks ++ tail
    rw [updateDiagram, word_through_run]
    simp only [lead, tail, update, ite_true, markWord, List.map_append, List.append_assoc]
    rfl

/-- Inserting the two opposite rays adds an adjacent NS or SN pair. -/
theorem word_insert (checked : check runs = true) :
    ∃ lead tail, word runs = lead ++ tail ∧
      (word pair.diagram = lead ++ [.north, .south] ++ tail ∨
        word pair.diagram = lead ++ [.south, .north] ++ tail) := by
  obtain ⟨before, after, atRun⟩ := List.append_of_mem pair.member
  obtain ⟨original, inserted⟩ := pair.word_insert_at checked atRun
  refine ⟨_, _, original, ?_⟩
  rw [inserted]
  cases heading : pair.run.forward <;> cases label : pair.label <;>
    simp [markWord, marks, heading, label, Ray.reflectRows]

/-- A checked diagram with an isolated opposite-ray insertion certifies
acceptance of the resulting compass word. -/
theorem solveWordCached_insert (checked : check runs = true)
    (ordered : (pair.update pair.run).wellOrdered = true)
    (clear : ∀ r ∈ runs, ∀ p ∈ r.points, p < pair.left ∨ pair.right < p)
    (exposed : ∀ r ∈ runs, r.height < pair.run.height → r.covers pair.left = false) :
    GluingCandidate.solveWordCached (word pair.diagram) = true :=
  (GluingCandidate.AcceptedGap.solveWordCached_iff_diagram _).mpr
    ⟨pair.diagram, rfl, pair.check_insert checked ordered clear exposed⟩

end IsolatedRayPair

end MapFolding.RayDiagram
