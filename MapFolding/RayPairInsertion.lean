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

private theorem update_of_ne {r : Run} (ne : r ≠ pair.run) : pair.update r = r := by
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

private theorem old_points_update {r : Run} {p : Nat} (old : p ∈ r.points) :
    p ∈ (pair.update r).points := by
  simp only [Run.points, List.cons_append, List.mem_cons, List.mem_append, List.mem_map, List.not_mem_nil, or_false] at old ⊢
  obtain rfl | ⟨m, hm, rfl⟩ | rfl := old
  · exact Or.inl rfl
  · exact Or.inr (Or.inl ⟨m, pair.mem_marks_update.mpr (Or.inl hm), rfl⟩)
  · exact Or.inr (Or.inr rfl)

private theorem new_point_or_old {r : Run} {p : Nat} (mem : p ∈ (pair.update r).points) :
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

private theorem old_segment_or_new_end {r : Run}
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

private theorem covers_pair_eq (clear : ∀ r ∈ runs, ∀ p ∈ r.points, p < pair.left ∨ pair.right < p)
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

private theorem visible_at_pair_eq (clear : ∀ r ∈ runs, ∀ p ∈ r.points, p < pair.left ∨ pair.right < p)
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

private theorem balanceWhere_append (selected : Mark → Bool) (xs ys : List Mark) :
    balanceWhere selected (xs ++ ys) = balanceWhere selected xs + balanceWhere selected ys := by
  simp [balanceWhere, List.filter_append, List.map_append, balance_append]

private theorem pair_balance (selected : Mark → Bool)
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

private theorem not_constrained_of_exposed_end {rs : List Run} {r : Run} {a b p : Nat}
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

private theorem station_mem_old_points {p : Nat} (mem : p ∈ stationAbscissas runs) :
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



private theorem point_order_update (checked : check runs = true)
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

private theorem point_of_mark {r : Run} {m : Mark} (mem : m ∈ r.marks) : m.1 ∈ r.points :=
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

private theorem word_cons (r : Run) (tail : List Run) :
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

/-- Markers on a checked run are strictly ordered in its traversal direction. -/
theorem Run.marks_in_traversal_order {r : Run} (ordered : r.wellOrdered = true) :
    r.marks.Pairwise (fun a b => if r.forward then a.1 < b.1 else b.1 < a.1) := by
  have sorted := r.marks_increasing ordered
  cases heading : r.forward <;>
    simpa [Run.marksLeftToRight, heading, List.pairwise_reverse] using sorted

private theorem constant_or_opposite_marks (a : Mark) (tail : List Mark) :
    (∀ b ∈ tail, b.2 = a.2) ∨
      ∃ pre m n post, a :: tail = pre ++ m :: n :: post ∧ n.2 = m.2.reflectRows := by
  induction tail generalizing a with
  | nil => exact Or.inl (by simp)
  | cons b rest ih =>
    by_cases same : b.2 = a.2
    · rcases ih b with constant | ⟨pre, m, n, post, read, opposite⟩
      · exact Or.inl fun c hc => ((List.mem_cons.mp hc).elim (fun eq => congrArg Prod.snd eq)
          (constant c)).trans same
      · exact Or.inr ⟨a :: pre, m, n, post, congrArg (List.cons a) read, opposite⟩
    · exact Or.inr ⟨[], a, b, rest, rfl, by
        cases ha : a.2 <;> cases hb : b.2 <;> simp_all [Ray.reflectRows]⟩

private theorem balanced_marks_have_opposite_pair (a : Mark) (tail : List Mark)
    (balanced : balance ((a :: tail).map Prod.snd) = 0) :
    ∃ pre m n post, a :: tail = pre ++ m :: n :: post ∧ n.2 = m.2.reflectRows := by
  rcases constant_or_opposite_marks a tail with constant | pair
  · have count (xs : List Mark) (same : ∀ b ∈ xs, b.2 = a.2) :
        balance (xs.map Prod.snd) = (xs.length : Int) * a.2.turn := by
      induction xs with
      | nil => simp [balance]
      | cons b bs ih =>
        simp [balance, same b (by simp), ih (fun c hc => same c (by simp [hc])),
          add_mul, Int.add_comm]
    have total := count (a :: tail) (fun b mem => (List.mem_cons.mp mem).elim
      (fun eq => congrArg Prod.snd eq) (constant b))
    rw [balanced, List.length_cons] at total
    cases h : a.2 <;> simp [h, Ray.turn] at total <;> omega
  · exact pair

private theorem Run.travel_order {r : Run} (ordered : r.wellOrdered = true) :
    r.points.Pairwise (fun p q => if r.forward then p < q else q < p) := by
  have sorted := r.pointsLeftToRight_increasing ordered
  cases heading : r.forward <;> simpa [Run.pointsLeftToRight, heading, List.pairwise_reverse] using sorted

/-- In an exposed window, adding a balanced block of rays preserves the
diagram checks. The surrounding markers and all run endpoints stay fixed. -/
theorem check_insert_balanced_marks {before after : List Run} {r : Run}
    (checked : check (before ++ r :: after) = true)
    (pre post : List Mark) (read : r.marks = pre ++ post) (added : List Mark)
    (balanced : balance (added.map Prod.snd) = 0)
    (ordered : ({r with marks := pre ++ added ++ post} : Run).wellOrdered = true)
    {left right : Nat} (inside : ∀ m ∈ added, left ≤ m.1 ∧ m.1 ≤ right)
    (clear : ∀ s ∈ before ++ r :: after, ∀ p ∈ s.points, p < left ∨ right < p)
    (exposed : ∀ s ∈ before ++ r :: after, s.height < r.height → s.covers left = false) :
    check (before ++ {r with marks := pre ++ added ++ post} :: after) = true := by
  classical
  induction added using (measure List.length).wf.induction with
  | h added ih =>
    cases added with
    | nil =>
      simp only [List.append_nil]
      cases r
      cases read
      exact checked
    | cons first tail =>
      obtain ⟨front, a, b, back, spell, opposite⟩ := balanced_marks_have_opposite_pair first tail balanced
      rw [spell] at balanced ordered inside ⊢
      let kept := front ++ back
      let shorter := {r with marks := pre ++ kept ++ post}
      let full := {r with marks := pre ++ (front ++ a :: b :: back) ++ post}
      let lower := min a.1 b.1
      let upper := max a.1 b.1
      have shorterLength : kept.length < (first :: tail).length := by rw [spell]; simp [kept]
      have shorterBalance : balance (kept.map Prod.snd) = 0 := by
        have neutral : a.2.turn + b.2.turn = 0 := by cases h : a.2 <;> simp [opposite, h, Ray.reflectRows, Ray.turn]
        simp only [kept, List.map_append, List.map_cons, balance_append, balance] at balanced ⊢
        omega
      have keepSub : kept.Sublist (front ++ a :: b :: back) := by
        exact (List.Sublist.refl front).append (List.Sublist.cons _ (List.Sublist.cons _ (List.Sublist.refl back)))
      have marksSub : shorter.marks.Sublist full.marks :=
        ((List.Sublist.refl pre).append keepSub).append (List.Sublist.refl post)
      have pointsSub : shorter.points.Sublist full.points :=
        ((marksSub.map Prod.fst).append (List.Sublist.refl [r.finish])).cons_cons r.start
      have shorterOrder : shorter.wellOrdered = true := by
        have sorted := (Run.travel_order ordered).sublist pointsSub
        unfold Run.wellOrdered
        rw [List.all_eq_true]
        intro p hp
        have bound := rel_of_adjacent sorted hp
        obtain ⟨u, v⟩ := p
        change (if r.forward then decide (u < v) else decide (v < u)) = true
        change (if r.forward then u < v else v < u) at bound
        cases heading : r.forward <;> simp_all
      have valid := ih kept shorterLength shorterBalance shorterOrder
        (fun m hm => inside m (keepSub.subset hm))
      let current := before ++ shorter :: after
      let leftMarks := pre ++ front
      let rightMarks := back ++ post
      let leftPoints := r.start :: leftMarks.map Prod.fst
      let rightPoints := rightMarks.map Prod.fst ++ [r.finish]
      have travels : (leftPoints ++ a.1 :: b.1 :: rightPoints).Pairwise
          (fun x y => if r.forward then x < y else y < x) := by
        have expanded : full.points = leftPoints ++ a.1 :: b.1 :: rightPoints := by
          simp [full, Run.points, leftPoints, rightPoints, leftMarks, rightMarks, List.append_assoc]
        rw [← expanded]
        exact Run.travel_order ordered
      obtain ⟨_, middle, leading⟩ := List.pairwise_append.mp travels
      have ab := (List.pairwise_cons.mp middle).1 b.1 (by simp)
      have apart : lower < upper := by cases h : r.forward <;> simp [h] at ab <;> simp [lower, upper] <;> omega
      let pair : IsolatedRayPair current :=
        ⟨shorter, List.mem_append_right _ List.mem_cons_self, leftMarks, rightMarks,
          by simp [shorter, kept, leftMarks, rightMarks, List.append_assoc], lower, upper, apart,
          if r.forward then a.2 else b.2⟩
      have pairMarks : pair.marks = [a, b] := by
        cases heading : r.forward
        · have lt : b.1 < a.1 := by simpa [heading] using ab
          have swap : b.2.reflectRows = a.2 := by rw [opposite, Ray.reflectRows_reflectRows]
          change decide (r.start < r.finish) = _ at heading
          simp [IsolatedRayPair.marks, pair, lower, upper, shorter, Run.forward, heading,
            Nat.min_eq_right lt.le, Nat.max_eq_left lt.le, swap]
        · have lt : a.1 < b.1 := by simpa [heading] using ab
          change decide (r.start < r.finish) = _ at heading
          simp [IsolatedRayPair.marks, pair, lower, upper, shorter, Run.forward, heading,
            Nat.min_eq_left lt.le, Nat.max_eq_right lt.le, ← opposite]
      have update : pair.update shorter = full := by
        change pair.update pair.run = full
        unfold IsolatedRayPair.update
        rw [ite_eq_left rfl, pairMarks]
        change {shorter with marks := leftMarks ++ [a, b] ++ rightMarks} = full
        simp [shorter, full, leftMarks, rightMarks, List.append_assoc]
      have fixed (s : Run) (hs : s ∈ before ++ after) : pair.update s = s := by
        apply pair.update_of_ne
        intro eq
        have height := congrArg Run.height eq
        change s.height = r.height at height
        have levels := heights_nodup_of_check checked
        rw [List.map_append, List.map_cons, List.nodup_append] at levels
        rcases List.mem_append.mp hs with early | late
        · exact levels.2.2 _ (List.mem_map_of_mem early) _ List.mem_cons_self height
        · exact (List.nodup_cons.mp levels.2.1).1 (height ▸ List.mem_map_of_mem late)
      have diagram : pair.diagram = before ++ full :: after := by
        simp only [IsolatedRayPair.diagram, current, List.map_append, List.map_cons, update]
        rw [List.map_congr_left (g := id) (fun s hs => fixed s (List.mem_append_left _ hs)),
          List.map_congr_left (g := id) (fun s hs => fixed s (List.mem_append_right _ hs))]
        simp
      have aInside := inside a (List.mem_append_right _ List.mem_cons_self)
      have bInside := inside b (List.mem_append_right _ (by simp))
      have lo : left ≤ lower := le_min aInside.1 bInside.1
      have hi : upper ≤ right := max_le aInside.2 bInside.2
      have clearShort (p : Nat) (hp : p ∈ shorter.points) : p < lower ∨ upper < p := by
        have points : shorter.points = leftPoints ++ rightPoints := by
          simp [shorter, kept, Run.points, leftPoints, rightPoints, leftMarks, rightMarks, List.append_assoc]
        rw [points] at hp
        rcases List.mem_append.mp hp with early | late
        · have pa := leading p early a.1 (by simp)
          have pb := leading p early b.1 (by simp)
          cases h : r.forward <;> simp [h] at pa pb <;> simp [lower, upper] <;> omega
        · have pa := (List.pairwise_cons.mp middle).1 p (by simp [late])
          have pb := (List.pairwise_cons.mp (List.pairwise_cons.mp middle).2).1 p late
          cases h : r.forward <;> simp [h] at pa pb <;> simp [lower, upper] <;> omega
      have oldMem (s : Run) (hs : s ∈ current) (ne : s ≠ shorter) : s ∈ before ++ r :: after := by
        simp only [current, List.mem_append, List.mem_cons, ne, false_or] at hs
        exact hs.elim (List.mem_append_left _) (fun mem => List.mem_append_right _ (List.mem_cons_of_mem _ mem))
      have clearPair (s : Run) (hs : s ∈ current) (p : Nat) (hp : p ∈ s.points) :
          p < pair.left ∨ pair.right < p := by
        by_cases eq : s = shorter
        · exact clearShort p (eq ▸ hp)
        · exact (clear s (oldMem s hs eq) p hp).imp (fun far => far.trans_le lo) (fun far => hi.trans_lt far)
      have exposedPair (s : Run) (hs : s ∈ current) (below : s.height < pair.run.height) :
          s.covers pair.left = false := by
        have old := oldMem s hs (fun eq => (lt_irrefl _) (eq ▸ below))
        have start := clear s old s.start (by simp [Run.points])
        have finish := clear s old s.finish (by simp [Run.points])
        have clearAtLeft := exposed s old below
        apply Bool.eq_false_iff.mpr
        intro covers
        have hit : s.left ≤ lower ∧ lower ≤ s.right := by simpa [pair, Run.covers] using covers
        have hitOld : s.covers left = true := by
          simp only [Run.covers, Bool.and_eq_true, decide_eq_true_eq]
          simp only [Run.left, Run.right, Nat.min_def, Nat.max_def] at hit ⊢
          have bound := apart.le.trans hi
          split_ifs at hit ⊢ <;> omega
        exact Bool.false_ne_true (clearAtLeft.symm.trans hitOld)
      exact diagram ▸ pair.check_insert valid (update.symm ▸ ordered) clearPair exposedPair

/-- A balanced ray block fits in a unit window between two successive
points of a run, provided no lower run crosses that window. -/
theorem exists_check_insert_balanced_rays_in_window {past future : List Run} {r : Run}
    (checked : check (past ++ r :: future) = true)
    (pre post : List Mark) (readMarks : r.marks = pre ++ post) (anchor : Nat)
    (starts : ∀ p ∈ r.start :: pre.map Prod.fst, if r.forward then p ≤ anchor else anchor < p)
    (finishes : ∀ p ∈ post.map Prod.fst ++ [r.finish], if r.forward then anchor < p else p ≤ anchor)
    (uncovered : ∀ s ∈ past ++ r :: future, s.height < r.height → s.left ≤ anchor → s.right ≤ anchor)
    (rays : List Ray) (balanced : balance rays = 0) :
    let left := word (past ++ [{r with marks := []}]) ++ IsolatedRayPair.markWord pre
    let right := IsolatedRayPair.markWord post ++ IsolatedRayPair.nextTurn r future ++ word future
    word (past ++ r :: future) = left ++ right ∧
      ∃ runs, check runs = true ∧
        word runs = left ++ rays.map (fun j => if j = .north then .north else .south) ++ right := by
  intro left right
  have wordSplit : word (past ++ r :: future) = left ++ right := by
    rw [IsolatedRayPair.word_through_run, readMarks]
    simp [left, right, IsolatedRayPair.markWord, List.append_assoc]
  refine ⟨wordSplit, ?_⟩
  by_cases empty : rays = []
  · subst rays
    exact ⟨past ++ r :: future, checked, by simpa using wordSplit⟩
  let scale := rays.length + 1
  have wide : 1 < scale := Nat.succ_lt_succ (List.length_pos_iff.mpr empty)
  let place (p : Nat) := scale * p
  let reindex := Run.reindex place id
  let host := reindex r
  let before := past.map reindex
  let after := future.map reindex
  let shift (m : Mark) := (place m.1, m.2)
  let preMarks := pre.map shift
  let postMarks := post.map shift
  let base := place anchor
  let marks := List.ofFn fun (i : Fin rays.length) =>
    (base + (if r.forward then i.val + 1 else rays.length - i.val), rays.get i)
  let extended := {host with marks := preMarks ++ marks ++ postMarks}
  have positive : 0 < scale := by simp [scale]
  have mono : StrictMono place := fun _ _ lt => Nat.mul_lt_mul_of_pos_left lt positive
  have geom : CoordinateOrder (past ++ r :: future) place id := ⟨fun _ _ => mono.lt_iff_lt, fun _ _ => Iff.rfl⟩
  have scaled : before ++ host :: after = (past ++ r :: future).map reindex := by simp [before, host, after]
  have valid : check (before ++ host :: after) = true := scaled ▸ geom.check_reindex.trans checked
  have direction : host.forward = r.forward := by
    change decide (place r.start < place r.finish) = decide (r.start < r.finish)
    simp [mono.lt_iff_lt]
  have next : place (anchor + 1) = base + scale := Nat.mul_succ _ _
  have bound (m : Mark) (mem : m ∈ marks) : base + 1 ≤ m.1 ∧ m.1 ≤ base + rays.length := by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp mem
    have index := i.isLt
    change base + 1 ≤ base + (if r.forward then i.val + 1 else rays.length - i.val) ∧ _
    cases r.forward
    · simp only [Bool.false_eq_true, ite_false]
      omega
    · simp only [ite_true]
      omega
  have labels : marks.map Prod.snd = rays := by
    simp [marks, List.map_ofFn, Function.comp_def]
  have markPoints (s : Run) : (reindex s).marks.map Prod.fst = (s.marks.map Prod.fst).map place := by
    change (s.marks.map fun m => (place m.1, m.2)).map Prod.fst = _
    rw [List.map_map, List.map_map]
    rfl
  have oldOrder := List.all_eq_true.mp (ordered_of_check valid) host (by simp)
  let travel (p q : Nat) : Prop := if r.forward then p < q else q < p
  let leading := host.start :: preMarks.map Prod.fst
  let trailing := postMarks.map Prod.fst ++ [host.finish]
  have prefixScaled : leading = (r.start :: pre.map Prod.fst).map place := by
    simp [leading, preMarks, shift, host, reindex, Run.reindex, List.map_map, Function.comp_def]
  have suffixScaled : trailing = (post.map Prod.fst ++ [r.finish]).map place := by
    simp [trailing, postMarks, shift, host, reindex, Run.reindex, List.map_map, Function.comp_def]
  have oldMarks : host.marks = preMarks ++ postMarks := by
    change r.marks.map shift = _
    rw [readMarks, List.map_append]
  have oldPoints : host.points = leading ++ trailing := by
    simp [leading, trailing, Run.points, oldMarks, List.append_assoc]
  have sorted : (leading ++ trailing).Pairwise travel := by
    rw [← oldPoints]
    simpa only [travel, direction] using Run.travel_order oldOrder
  obtain ⟨prefixOrder, suffixOrder, oldAcross⟩ := List.pairwise_append.mp sorted
  have prefixEdge (p : Nat) (mem : p ∈ leading) (m : Mark) (atMark : m ∈ marks) :
      travel p m.1 := by
    obtain ⟨old, kept, rfl⟩ := List.mem_map.mp (prefixScaled ▸ mem)
    have pos := starts old kept
    have bounds := bound m atMark
    cases dir : r.forward
    · have above := mono.monotone (Nat.succ_le_of_lt (by simpa [dir] using pos))
      rw [next] at above
      simp [travel, dir, scale] at above ⊢
      omega
    · have below := mono.monotone (show old ≤ anchor by simpa [dir] using pos)
      simpa [travel, dir] using (Nat.lt_succ_of_le below).trans_le bounds.1
  have suffixEdge (m : Mark) (atMark : m ∈ marks) (p : Nat) (mem : p ∈ trailing) :
      travel m.1 p := by
    obtain ⟨old, kept, rfl⟩ := List.mem_map.mp (suffixScaled ▸ mem)
    have pos := finishes old kept
    have bounds := bound m atMark
    cases dir : r.forward
    · have below := mono.monotone (show old ≤ anchor by simpa [dir] using pos)
      simpa [travel, dir] using (Nat.lt_succ_of_le below).trans_le bounds.1
    · have above := mono.monotone (Nat.succ_le_of_lt (by simpa [dir] using pos))
      rw [next] at above
      simp [travel, dir, scale] at above ⊢
      omega
  have markOrder : (marks.map Prod.fst).Pairwise travel := by
    rw [List.pairwise_iff_getElem, List.map_ofFn]
    intro i j ilt jlt ij
    rw [List.getElem_ofFn, List.getElem_ofFn]
    have ib : i < rays.length := by simpa [marks] using ilt
    have jb : j < rays.length := by simpa [marks] using jlt
    change travel (base + (if r.forward then i + 1 else rays.length - i))
      (base + (if r.forward then j + 1 else rays.length - j))
    cases heading : r.forward <;> simp [travel, heading] <;> omega
  have newPoints : extended.points = leading ++ marks.map Prod.fst ++ trailing := by
    simp [extended, leading, trailing, Run.points, List.map_append, List.append_assoc]
  have ordered : extended.wellOrdered = true := by
    have all : extended.points.Pairwise travel := by
      rw [newPoints, List.pairwise_append]
      refine ⟨List.pairwise_append.mpr ⟨prefixOrder, markOrder, ?_⟩, suffixOrder, ?_⟩
      · intro p hp q hq
        obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hq
        exact prefixEdge p hp m hm
      · intro p hp q hq
        rcases List.mem_append.mp hp with old | new
        · exact oldAcross p old q hq
        · obtain ⟨m, hm, rfl⟩ := List.mem_map.mp new
          exact suffixEdge m hm q hq
    unfold Run.wellOrdered
    rw [List.all_eq_true]
    rintro ⟨p, q⟩ adjacent
    have lt := rel_of_adjacent all adjacent
    change (if host.forward then decide (p < q) else decide (q < p)) = true
    change (if r.forward then p < q else q < p) at lt
    rw [direction]
    cases heading : r.forward <;> simp_all
  have clear (s : Run) (mem : s ∈ before ++ host :: after) (p : Nat) (point : p ∈ s.points) :
      p < base + 1 ∨ base + rays.length < p := by
    obtain ⟨old, _, rfl⟩ := List.mem_map.mp (scaled ▸ mem)
    have pointsMap : (reindex old).points = old.points.map place := by
      change place old.start :: ((reindex old).marks.map Prod.fst ++ [place old.finish]) = _
      simp only [markPoints, Run.points, List.map_cons, List.map_append, List.map_nil, List.cons_append]
    obtain ⟨q, _, rfl⟩ := List.mem_map.mp (pointsMap ▸ point)
    by_cases low : q ≤ anchor
    · exact Or.inl (Nat.lt_succ_of_le (mono.monotone low))
    · have above := mono.monotone (Nat.succ_le_of_lt (Nat.lt_of_not_ge low))
      rw [next] at above
      exact Or.inr (by have : rays.length < scale := Nat.lt_succ_self _; omega)
  have coverFree (s : Run) (mem : s ∈ before ++ host :: after) (low : s.height < host.height) :
      s.covers (base + 1) = false := by
    obtain ⟨old, oldMem, rfl⟩ := List.mem_map.mp (scaled ▸ mem)
    have lower : old.height < r.height := low
    have leftScale : (reindex old).left = place old.left := by
      change min (place old.start) (place old.finish) = place (min old.start old.finish)
      exact (mono.monotone.map_min).symm
    have rightScale : (reindex old).right = place old.right := by
      change max (place old.start) (place old.finish) = place (max old.start old.finish)
      exact (mono.monotone.map_max).symm
    apply Bool.eq_false_iff.mpr
    intro hits
    simp only [Run.covers, leftScale, rightScale, Bool.and_eq_true, decide_eq_true_eq] at hits
    have oldLo : old.left ≤ anchor := by
      by_contra! greater
      have limit := mono.monotone (Nat.succ_le_of_lt greater)
      rw [next] at limit
      omega
    have oldHi : anchor + 1 ≤ old.right := by
      by_contra! smaller
      have limit := mono.monotone (Nat.le_of_lt_succ smaller)
      change place old.right ≤ base at limit
      omega
    exact (Nat.not_succ_le_self _) (oldHi.trans (uncovered old oldMem lower oldLo))
  have newChecked := check_insert_balanced_marks valid preMarks postMarks oldMarks
    marks (labels.symm ▸ balanced) ordered bound clear coverFree
  refine ⟨before ++ extended :: after, newChecked, ?_⟩
  have emptyHost : {extended with marks := []} = reindex {r with marks := []} := rfl
  have leftRead : word (before ++ [{extended with marks := []}]) = word (past ++ [{r with marks := []}]) := by
    rw [emptyHost, show before ++ [reindex {r with marks := []}] =
      (past ++ [{r with marks := []}]).map reindex by simp [before]]
    exact (show CoordinateOrder (past ++ [{r with marks := []}]) place id from
      ⟨fun _ _ => mono.lt_iff_lt, fun _ _ => Iff.rfl⟩).word_reindex
  have rightRead : word after = word future :=
    (show CoordinateOrder future place id from ⟨fun _ _ => mono.lt_iff_lt, fun _ _ => Iff.rfl⟩).word_reindex
  have nextRead : IsolatedRayPair.nextTurn extended after = IsolatedRayPair.nextTurn r future := by
    cases future <;> rfl
  rw [IsolatedRayPair.word_through_run, leftRead, rightRead, nextRead]
  simp [left, right, extended, preMarks, postMarks, IsolatedRayPair.markWord, List.map_append, List.append_assoc,
    ← labels, List.map_map, Function.comp_def, shift]

/-- The ordered abscissas between the two halves of a run's marker list. -/
def Run.gapBetweenMarks (r : Run) (pre post : List Mark) : Nat × Nat :=
  let a := (r.start :: pre.map Prod.fst).getLast (by simp)
  let b := (post.map Prod.fst ++ [r.finish]).head (by simp)
  (min a b, max a b)

/-- Every unconstrained segment can be subdivided by a balanced ray block.
The split of the marker list specifies the gap and the insertion index. -/
theorem exists_check_insert_balanced_rays_in_unconstrained_gap {past future : List Run} {r : Run}
    (checked : check (past ++ r :: future) = true)
    (pre post : List Mark) (readMarks : r.marks = pre ++ post)
    (unconstrained : constrained (past ++ r :: future) r
      (r.gapBetweenMarks pre post).1 (r.gapBetweenMarks pre post).2 = false)
    (rays : List Ray) (balanced : balance rays = 0) :
    let left := word (past ++ [{r with marks := []}]) ++ IsolatedRayPair.markWord pre
    let right := IsolatedRayPair.markWord post ++ IsolatedRayPair.nextTurn r future ++ word future
    word (past ++ r :: future) = left ++ right ∧
      ∃ runs, check runs = true ∧
        word runs = left ++ rays.map (fun j => if j = .north then .north else .south) ++ right := by
  classical
  let leading := r.start :: pre.map Prod.fst
  let trailing := post.map Prod.fst ++ [r.finish]
  let a := leading.getLast (by simp [leading])
  let b := trailing.head (by simp [trailing])
  change constrained (past ++ r :: future) r (min a b) (max a b) = false at unconstrained
  obtain ⟨anchor, lo, hi, uncovered⟩ :
      ∃ t, min a b ≤ t ∧ t < max a b ∧
        ∀ s ∈ past ++ r :: future, s.height < r.height → s.left ≤ t → s.right ≤ t := by
    by_contra! absent
    exact Bool.false_ne_true (unconstrained.symm.trans
      ((constrained_iff _ _ _ _).mpr fun t tl tr => absent t tl tr))
  have ordered := List.all_eq_true.mp (ordered_of_check checked) r (List.mem_append_right _ List.mem_cons_self)
  have points : r.points = leading ++ trailing := by
    simp [Run.points, leading, trailing, readMarks, List.append_assoc]
  obtain ⟨leadOrder, trailOrder, across⟩ := List.pairwise_append.mp (points ▸ Run.travel_order ordered)
  have lastPoint : leading = leading.dropLast ++ [a] := (List.dropLast_append_getLast (by simp [leading])).symm
  have firstPoint : trailing = b :: trailing.tail := (List.cons_head_tail (by simp [trailing])).symm
  have ab := across a (by rw [lastPoint]; simp) b (by rw [firstPoint]; simp)
  have firstBound (p : Nat) (mem : p ∈ leading) : if r.forward then p ≤ a else a ≤ p := by
    rw [lastPoint] at mem leadOrder
    rcases List.mem_append.mp mem with before | final
    · have rel := (List.pairwise_append.mp leadOrder).2.2 _ before a (by simp)
      cases dir : r.forward <;> simp [dir] at rel ⊢ <;> exact rel.le
    · rw [List.mem_singleton.mp final]
      split <;> exact le_rfl
  have lastBound (p : Nat) (mem : p ∈ trailing) : if r.forward then b ≤ p else p ≤ b := by
    rw [firstPoint] at mem trailOrder
    rcases List.mem_cons.mp mem with initial | after
    · rw [initial]
      split <;> exact le_rfl
    · have rel := (List.pairwise_cons.mp trailOrder).1 _ after
      cases dir : r.forward <;> simp [dir] at rel ⊢ <;> exact rel.le
  refine exists_check_insert_balanced_rays_in_window checked pre post readMarks anchor ?_ ?_ uncovered rays balanced
  · intro p mem
    have bound := firstBound p mem
    cases dir : r.forward
    · simp only [dir, Bool.false_eq_true, ↓reduceIte] at ab bound ⊢
      exact (by simpa only [max_eq_left ab.le] using hi : anchor < a).trans_le bound
    · simp only [dir, ↓reduceIte] at ab bound ⊢
      exact bound.trans (by simpa only [min_eq_left ab.le] using lo)
  · intro p mem
    have bound := lastBound p mem
    cases dir : r.forward
    · simp only [dir, Bool.false_eq_true, ↓reduceIte] at ab bound ⊢
      exact bound.trans (by simpa only [min_eq_right ab.le] using lo)
    · simp only [dir, ↓reduceIte] at ab bound ⊢
      exact (by simpa only [max_eq_right ab.le] using hi : anchor < b).trans_le bound

/-- If no lower run reaches the terminal endpoint, its last gap is
unconstrained. This can hold with higher runs over the endpoint. -/
theorem final_gap_unconstrained_of_exposed_finish {past : List Run} {last : Run}
    (checked : check (past ++ [last]) = true)
    (exposed : ∀ s ∈ past, s.height < last.height → s.covers last.finish = false) :
    constrained (past ++ [last]) last
      (last.gapBetweenMarks last.marks []).1 (last.gapBetweenMarks last.marks []).2 = false := by
  let points := last.start :: last.marks.map Prod.fst
  let penultimate := points.getLast (by simp [points])
  have ordered := List.all_eq_true.mp (ordered_of_check checked) last (by simp)
  have travel := Run.travel_order ordered
  change (points ++ [last.finish]).Pairwise _ at travel
  have lt := (List.pairwise_append.mp travel).2.2 penultimate (List.getLast_mem _) last.finish (by simp)
  change constrained (past ++ [last]) last (min penultimate last.finish) (max penultimate last.finish) = false
  apply IsolatedRayPair.not_constrained_of_exposed_end (p := last.finish)
  · cases dir : last.forward
    · have ahead : last.finish < penultimate := by simpa [dir] using lt
      simpa only [min_eq_right ahead.le, max_eq_left ahead.le] using ahead
    · have ahead : penultimate < last.finish := by simpa [dir] using lt
      simpa only [min_eq_left ahead.le, max_eq_right ahead.le] using ahead
  · rcases le_total penultimate last.finish with left | right
    · exact Or.inr (max_eq_right left).symm
    · exact Or.inl (min_eq_right right).symm
  · intro s mem low
    rcases List.mem_append.mp mem with earlier | eq
    · exact exposed s earlier low
    · exact (lt_irrefl _ (List.mem_singleton.mp eq ▸ low)).elim

/-- At the final gap it suffices that no lower run reaches the endpoint. -/
theorem exists_check_append_balanced_rays {past : List Run} {last : Run}
    (checked : check (past ++ [last]) = true)
    (exposed : ∀ s ∈ past, s.height < last.height → s.covers last.finish = false)
    (rays : List Ray) (balanced : balance rays = 0) :
    ∃ runs, check runs = true ∧
      word runs = word (past ++ [last]) ++ rays.map (fun j => if j = .north then .north else .south) := by
  obtain ⟨read, runs, valid, insertion⟩ := exists_check_insert_balanced_rays_in_unconstrained_gap
    (future := []) checked last.marks [] (by simp)
    (final_gap_unconstrained_of_exposed_finish checked exposed) rays balanced
  simp only [IsolatedRayPair.nextTurn, IsolatedRayPair.markWord, List.map_nil,
    show word [] = [] from rfl, List.append_nil] at read insertion
  exact ⟨runs, valid, read.symm ▸ insertion⟩

/-- Remove two consecutive opposite markers from a checked diagram if
the closed interval between them contains no point of another run. -/
theorem check_delete_isolated_pair {runs before after : List Run} {r : Run}
    (checked : check runs = true) (atRun : runs = before ++ r :: after)
    {marksBefore marksAfter : List Mark} {a b : Mark}
    (read : r.marks = marksBefore ++ a :: b :: marksAfter) (opposite : b.2 = a.2.reflectRows)
    (clearOthers : ∀ s ∈ before ++ after, ∀ p ∈ s.points,
      p < min a.1 b.1 ∨ max a.1 b.1 < p) :
    check (before ++ {r with marks := marksBefore ++ marksAfter} :: after) = true := by
  let shorter := {r with marks := marksBefore ++ marksAfter}
  let remaining := before ++ shorter :: after
  have rmem : r ∈ runs := atRun ▸ List.mem_append_right before List.mem_cons_self
  have ordered := List.all_eq_true.mp (ordered_of_check checked) r rmem
  have sorted := r.pointsLeftToRight_increasing ordered
  have travel : r.points.Pairwise (fun x y => if r.forward then x < y else y < x) := by
    cases heading : r.forward <;>
      simpa [Run.pointsLeftToRight, heading, List.pairwise_reverse] using sorted
  let lhs := r.start :: marksBefore.map Prod.fst
  let rhs := marksAfter.map Prod.fst ++ [r.finish]
  have points : r.points = lhs ++ a.1 :: b.1 :: rhs := by
    simp [Run.points, read, lhs, rhs, List.map_append]
  obtain ⟨_, tail, cross⟩ := List.pairwise_append.mp (points ▸ travel)
  have ⟨_, betweenB⟩ := List.pairwise_cons.mp tail
  have ab := (List.pairwise_cons.mp tail).1 b.1 (by simp)
  have apart : min a.1 b.1 < max a.1 b.1 := by
    cases heading : r.forward <;> simp only [heading, Bool.false_eq_true, ↓reduceIte] at ab <;> omega
  let pair : IsolatedRayPair remaining :=
    { run := shorter
      member := List.mem_append_right before List.mem_cons_self
      prefixMarks := marksBefore
      suffixMarks := marksAfter
      oldMarks := rfl
      left := min a.1 b.1
      right := max a.1 b.1
      apart := apart
      label := if r.forward then a.2 else b.2 }
  have clearShort : ∀ p ∈ shorter.points, p < pair.left ∨ pair.right < p := by
    have reduced : shorter.points = lhs ++ rhs := by
      simp [shorter, Run.points, lhs, rhs, List.map_append, List.append_assoc]
    intro p hp
    rw [reduced] at hp
    change p < min a.1 b.1 ∨ max a.1 b.1 < p
    rcases List.mem_append.mp hp with left | right
    · have pa := cross p left a.1 List.mem_cons_self
      have pb := cross p left b.1 (by simp)
      cases heading : r.forward <;> simp only [heading, Bool.false_eq_true, ↓reduceIte] at pa pb <;> omega
    · have pa := (List.pairwise_cons.mp tail).1 p (List.mem_cons_of_mem _ right)
      have pb := (List.pairwise_cons.mp betweenB).1 p right
      cases heading : r.forward <;> simp only [heading, Bool.false_eq_true, ↓reduceIte] at pa pb <;> omega
  have clear : ∀ s ∈ remaining, ∀ p ∈ s.points, p < pair.left ∨ pair.right < p := by
    intro s smem
    rcases List.mem_append.mp smem with left | rest
    · exact clearOthers s (List.mem_append_left _ left)
    · rcases List.mem_cons.mp rest with rfl | right
      · exact clearShort
      · exact clearOthers s (List.mem_append_right _ right)
  have newMarks : pair.marks = [a, b] := by
    cases heading : r.forward
    · have lt : b.1 < a.1 := by simpa [heading] using ab
      have opposite' : b.2.reflectRows = a.2 := by rw [opposite, Ray.reflectRows_reflectRows]
      simp only [IsolatedRayPair.marks, pair, shorter, show shorter.forward = r.forward from rfl,
        heading, Bool.false_eq_true, ↓reduceIte, Nat.min_eq_right lt.le, Nat.max_eq_left lt.le, opposite']
    · have lt : a.1 < b.1 := by simpa [heading] using ab
      simp only [IsolatedRayPair.marks, pair, shorter, show shorter.forward = r.forward from rfl,
        heading, ↓reduceIte, Nat.min_eq_left lt.le, Nat.max_eq_right lt.le, ← opposite]
  have updated : pair.update shorter = r := by
    simp only [IsolatedRayPair.update, show pair.run = shorter from rfl, ite_true, newMarks]
    cases r
    simp only [shorter, pair, List.append_assoc, List.cons_append, List.nil_append] at read ⊢
    rw [← read]
  have heights := heights_nodup_of_check checked
  rw [atRun, List.map_append, List.map_cons, List.nodup_append] at heights
  have beforeNe (s : Run) (mem : s ∈ before) : s ≠ shorter := by
    intro eq
    have hs := List.mem_map_of_mem (f := Run.height) mem
    have same := congrArg Run.height eq
    change s.height = r.height at same
    exact heights.2.2 _ hs _ List.mem_cons_self same
  have afterNe (s : Run) (mem : s ∈ after) : s ≠ shorter := by
    intro eq
    have hs := List.mem_map_of_mem (f := Run.height) mem
    exact (List.nodup_cons.mp heights.2.1).1 ((congrArg Run.height eq) ▸ hs)
  have unchanged (rs : List Run) (noMatch : ∀ s ∈ rs, s ≠ shorter) : rs.map pair.update = rs := by
    calc
      rs.map pair.update = rs.map id := List.map_congr_left fun s hs => pair.update_of_ne (noMatch s hs)
      _ = rs := List.map_id rs
  have reads : pair.diagram = runs := by
    simp only [IsolatedRayPair.diagram, remaining, List.map_append, List.map_cons,
      unchanged before beforeNe, unchanged after afterNe, updated, atRun]
  exact pair.check_delete (reads.symm ▸ checked) clear

/-- Space the abscissas and insert an NS or SN pair immediately to the
right of an exposed position. The two bounds specify the location in
the selected run's marker list. The new diagram preserves heights and triples both endpoints of each run. -/
theorem exists_checked_insert_at_exposed_position_with_bounds {runs beforeRuns afterRuns : List Run} {r : Run}
    (checked : check runs = true) (atRun : runs = beforeRuns ++ r :: afterRuns)
    (prefixMarks suffixMarks : List Mark) (read : r.marks = prefixMarks ++ suffixMarks)
    (atX : Nat) (label : Ray)
    (before : ∀ p ∈ r.start :: prefixMarks.map Prod.fst,
      if r.forward then p ≤ atX else atX < p)
    (after : ∀ p ∈ suffixMarks.map Prod.fst ++ [r.finish],
      if r.forward then atX < p else p ≤ atX)
    (exposed : ∀ s ∈ runs, s.height < r.height → s.covers atX = false) :
    ∃ result : List Run, check result = true ∧
      word result = word (beforeRuns ++ [{r with marks := []}]) ++
        IsolatedRayPair.markWord (prefixMarks ++ [(0, label), (0, label.reflectRows)] ++ suffixMarks) ++
        IsolatedRayPair.nextTurn r afterRuns ++ word afterRuns ∧
      result.map (fun s => (s.start,s.finish,s.height)) =
        runs.map (fun s => (3 * s.start,3 * s.finish,s.height)) := by
  have member : r ∈ runs := atRun ▸ List.mem_append_right beforeRuns List.mem_cons_self
  let scale := Run.reindex (fun p => 3 * p) id
  let shift (m : Mark) : Mark := (3 * m.1, m.2)
  have reindex (rs : List Run) : CoordinateOrder rs (fun p => 3 * p) id :=
    ⟨fun {_ _} _ _ => by omega, fun {_ _} _ _ => Iff.rfl⟩
  let pair : IsolatedRayPair (runs.map scale) := {
    run := scale r
    member := List.mem_map_of_mem member
    prefixMarks := prefixMarks.map shift
    suffixMarks := suffixMarks.map shift
    oldMarks := by
      change r.marks.map shift = _
      rw [read, List.map_append]
    left := 3 * atX + 1
    right := 3 * atX + 2
    apart := by omega
    label := if r.forward then label else label.reflectRows
  }
  have heads : (scale r).forward = r.forward := by
    change decide (3 * r.start < 3 * r.finish) = decide (r.start < r.finish)
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    omega
  have mapMarks (ms : List Mark) : (ms.map shift).map Prod.fst = (ms.map Prod.fst).map (3 * ·) := by
    simp only [List.map_map]
    rfl
  have newBefore : ∀ p ∈ pair.run.start :: pair.prefixMarks.map Prod.fst,
      if pair.run.forward then p < pair.left else pair.right < p := by
    change ∀ p ∈ 3 * r.start :: (prefixMarks.map shift).map Prod.fst,
      if (scale r).forward then p < 3 * atX + 1 else 3 * atX + 2 < p
    rw [heads, mapMarks, ← List.map_cons]
    intro p mem
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp mem
    have bound := before q hq
    cases heading : r.forward <;> simp [heading] at bound ⊢ <;> omega
  have newAfter : ∀ p ∈ pair.suffixMarks.map Prod.fst ++ [pair.run.finish],
      if pair.run.forward then pair.right < p else p < pair.left := by
    change ∀ p ∈ (suffixMarks.map shift).map Prod.fst ++ [3 * r.finish],
      if (scale r).forward then 3 * atX + 2 < p else p < 3 * atX + 1
    rw [heads, mapMarks, ← List.map_singleton, ← List.map_append]
    intro p mem
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp mem
    have bound := after q hq
    cases heading : r.forward <;> simp [heading] at bound ⊢ <;> omega
  have clear : ∀ s ∈ runs.map scale, ∀ p ∈ s.points, p < pair.left ∨ pair.right < p := by
    intro s hs p hp
    obtain ⟨q, _, rfl⟩ := List.mem_map.mp hs
    have points : (scale q).points = q.points.map (3 * ·) := by
      change 3 * q.start :: ((q.marks.map shift).map Prod.fst ++ [3 * q.finish]) = _
      simp [Run.points, mapMarks, List.map_append]
    rw [points] at hp
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp hp
    change 3 * u < 3 * atX + 1 ∨ 3 * atX + 2 < 3 * u
    omega
  have newExposed : ∀ s ∈ runs.map scale, s.height < pair.run.height → s.covers pair.left = false := by
    intro s hs low
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hs
    apply Bool.eq_false_iff.mpr
    intro cover
    have within : min (3 * q.start) (3 * q.finish) ≤ 3 * atX + 1 ∧
        3 * atX + 1 ≤ max (3 * q.start) (3 * q.finish) := by
      simpa [Run.covers, Run.left, Run.right, scale, Run.reindex, pair] using cover
    have span : q.left ≤ atX ∧ atX ≤ q.right := by
      simp only [Nat.min_def, Nat.max_def, Run.left, Run.right] at within ⊢
      split_ifs at within ⊢ <;> omega
    have oldCover : q.covers atX = true := by simp [Run.covers, span.1, span.2]
    exact Bool.false_ne_true ((exposed q hq low).symm.trans oldCover)
  have oldValid : check (runs.map scale) = true := (reindex runs).check_reindex.trans checked
  have scaledAt : runs.map scale = beforeRuns.map scale ++ pair.run :: afterRuns.map scale := by
    simp [atRun, pair]
  have inserted := (pair.word_insert_at oldValid scaledAt).2
  have emptyScaled : ({pair.run with marks := []} : Run) = scale {r with marks := []} := rfl
  have markLabels (ms : List Mark) : IsolatedRayPair.markWord (ms.map shift) = IsolatedRayPair.markWord ms := by
    simp only [IsolatedRayPair.markWord, List.map_map]
    rfl
  have nextScaled : IsolatedRayPair.nextTurn pair.run (afterRuns.map scale) =
      IsolatedRayPair.nextTurn r afterRuns := by
    cases afterRuns <;> rfl
  have pairLabels : IsolatedRayPair.markWord pair.marks =
      IsolatedRayPair.markWord [(0, label), (0, label.reflectRows)] := by
    have heading : pair.run.forward = r.forward := heads
    cases forward : r.forward <;> cases label <;>
      simp [IsolatedRayPair.marks, IsolatedRayPair.markWord, heading, forward, pair, Ray.reflectRows]
  refine ⟨pair.diagram, pair.check_insert_between oldValid newBefore newAfter clear newExposed, ?_, ?_⟩
  · rw [inserted, emptyScaled, ← List.map_singleton, ← List.map_append,
      (reindex _).word_reindex, nextScaled, (reindex afterRuns).word_reindex, pairLabels]
    change _ ++ IsolatedRayPair.markWord (prefixMarks.map shift) ++ _ ++
      (IsolatedRayPair.markWord (suffixMarks.map shift) ++ _ ++ _) = _
    rw [markLabels, markLabels]
    simp only [IsolatedRayPair.markWord, List.map_append, List.append_assoc]
  · unfold IsolatedRayPair.diagram
    simp only [List.map_map,Function.comp_def]
    rfl

/-- Space the abscissas and insert an NS or SN pair immediately to the
right of an exposed position. The two bounds specify the location in
the selected run's marker list. The label is the first in traversal order. -/
theorem exists_checked_insert_at_exposed_position {runs beforeRuns afterRuns : List Run} {r : Run}
    (checked : check runs = true) (atRun : runs = beforeRuns ++ r :: afterRuns)
    (prefixMarks suffixMarks : List Mark) (read : r.marks = prefixMarks ++ suffixMarks)
    (atX : Nat) (label : Ray)
    (before : ∀ p ∈ r.start :: prefixMarks.map Prod.fst,
      if r.forward then p ≤ atX else atX < p)
    (after : ∀ p ∈ suffixMarks.map Prod.fst ++ [r.finish],
      if r.forward then atX < p else p ≤ atX)
    (exposed : ∀ s ∈ runs, s.height < r.height → s.covers atX = false) :
    ∃ result : List Run, check result = true ∧
      word result = word (beforeRuns ++ [{r with marks := []}]) ++
        IsolatedRayPair.markWord (prefixMarks ++ [(0, label), (0, label.reflectRows)] ++ suffixMarks) ++
        IsolatedRayPair.nextTurn r afterRuns ++ word afterRuns := by
  obtain ⟨result,valid,reads,_⟩ := exists_checked_insert_at_exposed_position_with_bounds
    checked atRun prefixMarks suffixMarks read atX label before after exposed
  exact ⟨result,valid,reads⟩

/-- Space the abscissas and insert an NS or SN pair immediately to the
right of an exposed position. The two bounds specify the location in
the selected run's marker list. -/
theorem exists_checked_insert_of_exposed_position {runs : List Run} {r : Run}
    (checked : check runs = true) (member : r ∈ runs)
    (prefixMarks suffixMarks : List Mark) (read : r.marks = prefixMarks ++ suffixMarks)
    (atX : Nat) (label : Ray)
    (before : ∀ p ∈ r.start :: prefixMarks.map Prod.fst,
      if r.forward then p ≤ atX else atX < p)
    (after : ∀ p ∈ suffixMarks.map Prod.fst ++ [r.finish],
      if r.forward then atX < p else p ≤ atX)
    (exposed : ∀ s ∈ runs, s.height < r.height → s.covers atX = false) :
    ∃ result : List Run, check result = true ∧ ∃ lead tail,
      word runs = lead ++ tail ∧
      (word result = lead ++ [.north, .south] ++ tail ∨
        word result = lead ++ [.south, .north] ++ tail) := by
  obtain ⟨beforeRuns, afterRuns, atRun⟩ := List.append_of_mem member
  obtain ⟨result, valid, reads⟩ := exists_checked_insert_at_exposed_position checked atRun
    prefixMarks suffixMarks read atX (if r.forward then label else label.reflectRows) before after exposed
  let lead := word (beforeRuns ++ [{r with marks := []}]) ++ IsolatedRayPair.markWord prefixMarks
  let tail := IsolatedRayPair.markWord suffixMarks ++ IsolatedRayPair.nextTurn r afterRuns ++ word afterRuns
  refine ⟨result, valid, lead, tail, ?_, ?_⟩
  · rw [atRun, IsolatedRayPair.word_through_run, read]
    simp [lead, tail, IsolatedRayPair.markWord, List.map_append, List.append_assoc]
  · rw [reads]
    cases r.forward <;> cases label <;>
      simp [lead, tail, IsolatedRayPair.markWord, Ray.reflectRows, List.map_append, List.append_assoc]

/-- Insert the same opposite pair in every run that crosses a window
at or below a fixed height. The centerline and its heights are preserved. -/
structure AlignedRayPair (runs : List Run) where
  left : Nat
  right : Nat
  apart : left < right
  ceiling : Nat
  clear : ∀ r ∈ runs, ∀ p ∈ r.points, p < left ∨ right < p
  prefixMarks : Run → List Mark
  suffixMarks : Run → List Mark
  read : ∀ r, r.marks = prefixMarks r ++ suffixMarks r

namespace AlignedRayPair

variable {runs : List Run} (s : AlignedRayPair runs)

def selected (r : Run) : Bool := r.height ≤ s.ceiling && r.covers s.left

def added (r : Run) : List Mark :=
  if r.forward then [(s.left, .north), (s.right, .south)]
  else [(s.right, .south), (s.left, .north)]

def update (r : Run) : Run :=
  {r with marks := if s.selected r then s.prefixMarks r ++ s.added r ++ s.suffixMarks r else r.marks}

def diagram : List Run := runs.map s.update

@[simp] private theorem height_update (r : Run) : (s.update r).height = r.height := rfl
@[simp] private theorem start_update (r : Run) : (s.update r).start = r.start := rfl
@[simp] private theorem finish_update (r : Run) : (s.update r).finish = r.finish := rfl
@[simp] private theorem forward_update (r : Run) : (s.update r).forward = r.forward := rfl
@[simp] private theorem covers_update (r : Run) (x : Nat) :
    (s.update r).covers x = r.covers x := rfl

private def pair (s : AlignedRayPair runs) (r : Run) (mem : r ∈ runs) : IsolatedRayPair runs :=
  ⟨r, mem, s.prefixMarks r, s.suffixMarks r, s.read r, s.left, s.right, s.apart, .north⟩

private theorem update_eq_pair (r : Run) (mem : r ∈ runs) (hit : s.selected r = true) :
    s.update r = (s.pair r mem).update r := by
  simp [update, hit, IsolatedRayPair.update, IsolatedRayPair.marks, pair, added, Ray.reflectRows]
  rfl

private theorem update_of_not_selected (r : Run) (miss : s.selected r = false) :
    s.update r = r := by
  cases r
  simp [update, miss]

private theorem mem_added {r : Run} {m : Mark} :
    m ∈ s.added r ↔ m = (s.left, .north) ∨ m = (s.right, .south) := by
  cases heading : r.forward <;> simp [added, heading, or_comm]

private theorem mem_update {r : Run} {m : Mark} :
    m ∈ (s.update r).marks ↔ m ∈ r.marks ∨ s.selected r = true ∧ m ∈ s.added r := by
  cases hit : s.selected r
  · simp [update, hit]
  · rw [s.read r]
    simp only [update, hit, ↓reduceIte, List.mem_append, true_and]
    tauto

private theorem stations :
    stationAbscissas s.diagram = stationAbscissas runs := by
  simp [stationAbscissas, diagram, Function.comp_def]

private theorem joins_update (a b : Run) :
    joins s.diagram (s.update a) (s.update b) = joins runs a b := by
  simp only [joins, diagram, start_update, finish_update, forward_update, height_update,
    covers_update, List.all_map, Function.comp_def]
  rfl

private theorem visible_update (a b : Run) (x : Nat) :
    visible s.diagram (s.update a) (s.update b) x = visible runs a b x := by
  simp only [visible, diagram, List.any_map, Function.comp_def, height_update, covers_update]
  rfl

private theorem covers_pair (r : Run) (mem : r ∈ runs) :
    r.covers s.left = r.covers s.right :=
  (s.pair r mem).covers_pair_eq s.clear mem

private theorem visible_pair (a b : Run) (ha : a ∈ runs) (hb : b ∈ runs) :
    visible runs a b s.left = visible runs a b s.right :=
  (s.pair a ha).visible_at_pair_eq s.clear hb

private theorem connections (checked : check runs = true) : RunConnections s.diagram := by
  have old := RunConnections.of_check checked
  refine ⟨s.stations ▸ old.stations, ?_, ?_⟩
  · intro a b mem
    unfold diagram at mem
    rw [← List.map_tail, List.zip_map] at mem
    obtain ⟨⟨p, q⟩, adjacent, eq⟩ := List.mem_map.mp mem
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    rw [s.joins_update]
    exact old.connectors _ _ adjacent
  · intro r hr m hm
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hr
    rw [s.stations]
    rcases s.mem_update.mp hm with kept | ⟨_, added⟩
    · exact old.marks q hq m kept
    · intro mem
      obtain ⟨p, hp, point⟩ := IsolatedRayPair.station_mem_old_points mem
      have outside := s.clear p hp m.1 point
      have apart := s.apart
      rcases s.mem_added.mp added with rfl | rfl <;> simp at outside <;> omega

private theorem matched (checked : check runs = true) : matchingRays s.diagram = true := by
  have old := RunConditions.of_check checked
  simp only [matchingRays, diagram, List.all_map, Function.comp_def, List.all_eq_true]
  intro r hr m hm q hq
  change (if decide (q.height < r.height) && q.covers m.1 then
    (s.update q).marks.contains m else true) = true
  split
  · rename_i reaches
    obtain ⟨low, covers⟩ := Bool.and_eq_true_iff.mp reaches
    apply List.contains_iff_mem.mpr
    apply s.mem_update.mpr
    rcases s.mem_update.mp hm with kept | ⟨hit, added⟩
    · exact Or.inl (match_of_matchingRays old.matched hr hq kept (of_decide_eq_true low) covers)
    · refine Or.inr ⟨?_, ?_⟩
      · have bound := of_decide_eq_true (Bool.and_eq_true_iff.mp hit).1
        have lowQ := of_decide_eq_true low
        have left : q.covers s.left = true := by
          rcases s.mem_added.mp added with rfl | rfl
          · exact covers
          · exact (s.covers_pair q hq).trans covers
        simp [selected, show q.height ≤ s.ceiling by omega, left]
      · exact s.mem_added.mpr (s.mem_added.mp added)
  · rfl

private theorem exists_adjacent_through (t : Nat) (xs : List Nat)
    (left : ∃ x ∈ xs, x < t) (right : ∃ x ∈ xs, t < x)
    (clear : t ∉ xs) (ordered : xs.Pairwise (· < ·)) :
    ∃ a b, (a,b) ∈ xs.zip xs.tail ∧ a < t ∧ t < b := by
  induction xs with
  | nil => simp at left
  | cons a tail ih =>
    cases tail with
    | nil =>
      simpa using (show False by
        obtain ⟨b, hb, lo⟩ := left
        obtain ⟨c, hc, hi⟩ := right
        simp at hb hc
        omega)
    | cons b rest =>
      have lo : a < t := by
        obtain ⟨x, hx, lt⟩ := left
        rcases List.mem_cons.mp hx with rfl | hx
        · exact lt
        · exact ((List.pairwise_cons.mp ordered).1 x hx).trans lt
      by_cases hi : t < b
      · exact ⟨a,b,List.mem_cons_self,lo,hi⟩
      have neq : t ≠ b := fun eq => clear (by simp [eq])
      have restLeft : ∃ x ∈ b :: rest, x < t := ⟨b,by simp,by omega⟩
      have restRight : ∃ x ∈ b :: rest, t < x := by
        obtain ⟨x, hx, lt⟩ := right
        exact ⟨x, (List.mem_cons.mp hx).resolve_left (fun eq => lo.asymm (eq ▸ lt)), lt⟩
      obtain ⟨l,r,adjacent,lt,gt⟩ := ih restLeft restRight
        (fun mem => clear (List.mem_cons_of_mem _ mem)) (List.pairwise_cons.mp ordered).2
      exact ⟨l,r,List.mem_cons_of_mem _ adjacent,lt,gt⟩

private theorem window_segment {r : Run} (mem : r ∈ runs)
    (ordered : r.wellOrdered = true) (hit : s.selected r = true) :
    ∃ lo hi, (lo,hi) ∈ r.segments ∧ lo < s.left ∧ s.right < hi := by
  have pointL : r.left ∈ r.pointsLeftToRight := by
    simp [Run.pointsLeftToRight_eq]
  have pointR : r.right ∈ r.pointsLeftToRight := by
    simp [Run.pointsLeftToRight_eq]
  have ⟨lo, hi⟩ : r.left ≤ s.left ∧ s.left ≤ r.right := by
    simpa [Run.covers] using (Bool.and_eq_true_iff.mp hit).2
  have left := s.clear r mem r.left (Run.mem_pointsLeftToRight.mp pointL)
  have right := s.clear r mem r.right (Run.mem_pointsLeftToRight.mp pointR)
  have apart := s.apart
  have absent : s.left ∉ r.pointsLeftToRight := by
    intro atLeft
    have impossible := s.clear r mem s.left (Run.mem_pointsLeftToRight.mp atLeft)
    omega
  obtain ⟨a,b,adjacent,lt,gt⟩ := exists_adjacent_through s.left r.pointsLeftToRight
    ⟨r.left,pointL,by omega⟩ ⟨r.right,pointR,by omega⟩ absent
    (r.pointsLeftToRight_increasing ordered)
  have segment : (a,b) ∈ r.segments := adjacent
  have bend := s.clear r mem b (Run.segment_endpoints_mem segment).2
  exact ⟨a,b,segment,lt,by omega⟩

private theorem part_of_old_segment {r : Run} (mem : r ∈ runs)
    (ordered : r.wellOrdered = true) (updated : (s.update r).wellOrdered = true)
    {a b : Nat} (seg : (a,b) ∈ (s.update r).segments) :
    (a,b) ∈ r.segments ∨ s.selected r = true ∧
      ∃ lo hi, (lo,hi) ∈ r.segments ∧ lo < s.left ∧ s.right < hi ∧ lo ≤ a ∧ b ≤ hi := by
  cases hit : s.selected r
  · exact Or.inl (s.update_of_not_selected r hit ▸ seg)
  · let p := s.pair r mem
    have same := s.update_eq_pair r mem hit
    rw [same] at seg updated
    rcases p.old_segment_or_new_end ordered updated seg with old | ⟨_, new⟩
    · exact Or.inl old
    · obtain ⟨lo,hi,original,left,right⟩ := s.window_segment mem ordered hit
      obtain ⟨ptL,ptR⟩ := Run.segment_endpoints_mem original
      have low := (p.update r).no_point_inside_segment updated seg (p.old_points_update ptL)
      have high := (p.update r).no_point_inside_segment updated seg (p.old_points_update ptR)
      change a = s.left ∨ a = s.right ∨ b = s.left ∨ b = s.right at new
      have apart := s.apart
      exact Or.inr ⟨rfl,lo,hi,original,left,right,by rcases new with h|h|h|h <;> omega,
        by rcases new with h|h|h|h <;> omega⟩

private theorem balance_preserved {r : Run} (mem : r ∈ runs) {a b : Nat}
    (segment : (a,b) ∈ (s.update r).segments)
    (ordered : (s.update r).wellOrdered = true)
    (eligible : (a,b) ∈ r.segments ∨ s.selected r = true) :
    visibleBalance s.diagram (s.update r) a b = visibleBalance runs r a b := by
  have equalInterior : (a < s.left ∧ s.left < b) ↔ (a < s.right ∧ s.right < b) := by
    rcases eligible with old | hit
    · obtain ⟨lo,hi⟩ := Run.segment_endpoints_mem old
      have left := s.clear r mem a lo
      have right := s.clear r mem b hi
      have apart := s.apart
      omega
    · have leftMark : (s.left, Ray.north) ∈ (s.update r).marks :=
        s.mem_update.mpr (Or.inr ⟨hit,s.mem_added.mpr (Or.inl rfl)⟩)
      have rightMark : (s.right, Ray.south) ∈ (s.update r).marks :=
        s.mem_update.mpr (Or.inr ⟨hit,s.mem_added.mpr (Or.inr rfl)⟩)
      have left := (s.update r).no_point_inside_segment ordered segment
        (IsolatedRayPair.point_of_mark leftMark)
      have right := (s.update r).no_point_inside_segment ordered segment
        (IsolatedRayPair.point_of_mark rightMark)
      exact iff_of_false left right
  unfold visibleBalance
  have transport (q : Run) (x : Nat) :
      visible (runs.map s.update) (s.update q) (s.update r) x = visible runs q r x :=
    s.visible_update q r x
  simp only [diagram, List.map_map, Function.comp_def, transport]
  congr 1
  apply List.map_congr_left
  intro q hq
  cases hit : s.selected q
  · rw [s.update_of_not_selected q hit]
  · let selected (m : Mark) := a < m.1 && m.1 < b && visible runs q r m.1
    change balanceWhere selected (s.update q).marks = balanceWhere selected q.marks
    have both : selected (s.left, .north) = selected (s.right, .south) := by
      apply Bool.eq_iff_iff.mpr
      simp only [selected, s.visible_pair q r hq mem, Bool.and_eq_true, decide_eq_true_eq,
        equalInterior]
    let p := s.pair q hq
    have normalized : p.marks = s.added q := by
      simp [p, pair, IsolatedRayPair.marks, added, Ray.reflectRows]
    have balance : balanceWhere selected (s.added q) = 0 := by
      rw [← normalized]
      exact p.pair_balance selected both
    simp only [update, hit, ↓reduceIte, IsolatedRayPair.balanceWhere_append, balance, Int.add_zero]
    rw [← IsolatedRayPair.balanceWhere_append, ← s.read]

private theorem split_intervals {r : Run} (mem : r ∈ runs) (hit : s.selected r = true)
    (ordered : r.wellOrdered = true) (updated : (s.update r).wellOrdered = true)
    {a b lo hi : Nat} (seg : (a,b) ∈ (s.update r).segments) (original : (lo,hi) ∈ r.segments)
    (before : lo < s.left) (after : s.right < hi) (lower : lo ≤ a) (upper : b ≤ hi) :
    (a = lo ∧ b = s.left) ∨ (a = s.left ∧ b = s.right) ∨ (a = s.right ∧ b = hi) := by
  let p := s.pair r mem
  have eq := s.update_eq_pair r mem hit
  rw [eq] at seg updated
  have width := (p.update r).segment_lt updated seg
  have endpoints (c : Nat) (hc : c ∈ (p.update r).points) (loC : lo ≤ c) (hiC : c ≤ hi) :
      c = lo ∨ c = s.left ∨ c = s.right ∨ c = hi := by
    rcases p.new_point_or_old hc with old | ⟨_,added⟩
    · have no := r.no_point_inside_segment ordered original old
      exact (show c = lo ∨ c = hi by omega).imp_right (fun eq => Or.inr (Or.inr eq))
    · exact Or.inr (added.imp_right Or.inl)
  have aCases := endpoints a (Run.segment_endpoints_mem seg).1 lower (width.le.trans upper)
  have bCases := endpoints b (Run.segment_endpoints_mem seg).2 (lower.trans width.le) upper
  have markL : (s.left, Ray.north) ∈ (s.update r).marks :=
    s.mem_update.mpr (Or.inr ⟨hit,s.mem_added.mpr (Or.inl rfl)⟩)
  have markR : (s.right, Ray.south) ∈ (s.update r).marks :=
    s.mem_update.mpr (Or.inr ⟨hit,s.mem_added.mpr (Or.inr rfl)⟩)
  rw [eq] at markL markR
  have noL := (p.update r).no_point_inside_segment updated seg (IsolatedRayPair.point_of_mark markL)
  have noR := (p.update r).no_point_inside_segment updated seg (IsolatedRayPair.point_of_mark markR)
  have apart := s.apart
  omega

private theorem constrained_update (r : Run) (a b : Nat) :
    constrained s.diagram (s.update r) a b = constrained runs r a b := by
  apply Bool.eq_iff_iff.mpr
  simp only [constrained_iff, diagram, List.mem_map]
  constructor
  · intro cover p low high
    obtain ⟨_,⟨q,hq,rfl⟩,below,hlo,hhi⟩ := cover p low high
    exact ⟨q,hq,below,hlo,hhi⟩
  · intro cover p low high
    obtain ⟨q,hq,below,hlo,hhi⟩ := cover p low high
    exact ⟨s.update q,⟨q,hq,rfl⟩,below,hlo,hhi⟩

private theorem visibleBalance_eq_zero_of_no_visible_marks {r : Run} {a b : Nat}
    (empty : ∀ q ∈ runs, ∀ m ∈ q.marks, a < m.1 → m.1 < b → visible runs q r m.1 = false) :
    visibleBalance runs r a b = 0 := by
  unfold visibleBalance
  have none : ∀ q ∈ runs,
      balanceWhere (fun m => a < m.1 && m.1 < b && visible runs q r m.1) q.marks = 0 := by
    intro q hq
    have noMark : q.marks.filter (fun m => a < m.1 && m.1 < b && visible runs q r m.1) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro m hm
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      rintro ⟨⟨lo,hi⟩,seen⟩
      exact Bool.false_ne_true ((empty q hq m hm lo hi).symm.trans seen)
    simp [balanceWhere, noMark, balance]
  rw [show _ = runs.map (fun _ => (0 : Int)) from List.map_congr_left none]
  simp

/-- Inserting synchronized opposite rays preserves the check if every
covered fragment retains zero visible balance. -/
theorem check_diagram_of_split_balances (checked : check runs = true)
    (before : ∀ r, r ∈ runs → s.selected r = true →
      ∀ p ∈ r.start :: (s.prefixMarks r).map Prod.fst,
        if r.forward then p < s.left else s.right < p)
    (after : ∀ r, r ∈ runs → s.selected r = true →
      ∀ p ∈ (s.suffixMarks r).map Prod.fst ++ [r.finish],
        if r.forward then s.right < p else p < s.left)
    (balanced : ∀ r ∈ runs, s.selected r = true → ∀ lo hi,
      (lo,hi) ∈ r.segments → lo < s.left → s.right < hi →
      (constrained runs r lo s.left = true → visibleBalance runs r lo s.left = 0) ∧
      (constrained runs r s.right hi = true → visibleBalance runs r s.right hi = 0)) :
    check s.diagram = true := by
  have old := RunConditions.of_check checked
  have ordered (r : Run) (mem : r ∈ runs) : (s.update r).wellOrdered = true := by
    cases hit : s.selected r
    · rw [s.update_of_not_selected r hit]
      exact List.all_eq_true.mp old.ordered r mem
    · rw [s.update_eq_pair r mem hit]
      exact (s.pair r mem).point_order_update checked (before r mem hit) (after r mem hit)
  have heading : (runs.head?.map Run.forward).getD false = true := by
    have simple := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp checked).1).1
    simp only [simpleCenterline, Bool.and_eq_true] at simple
    exact simple.1.1.1.1.1.2
  refine (s.connections checked).check ⟨?_, ?_, s.matched checked, ?_⟩ ?_
  · simp only [diagram, List.all_map, Function.comp_def, List.all_eq_true]
    exact ordered
  · simpa only [diagram, List.map_map, Function.comp_def, height_update] using old.heights
  · simp only [balancedSegments, diagram, List.all_map, Function.comp_def, List.all_eq_true]
    intro r mem
    rintro ⟨a,b⟩ segment
    change (!constrained s.diagram (s.update r) a b ||
      visibleBalance s.diagram (s.update r) a b == 0) = true
    rcases s.part_of_old_segment mem (List.all_eq_true.mp old.ordered r mem)
        (ordered r mem) segment with kept | ⟨hit,lo,hi,original,left,right,lower,upper⟩
    · rw [s.balance_preserved mem segment (ordered r mem) (Or.inl kept)]
      rw [s.constrained_update]
      exact List.all_eq_true.mp (List.all_eq_true.mp old.balanced r mem) (a,b) kept
    · have interval := s.split_intervals mem hit (List.all_eq_true.mp old.ordered r mem)
        (ordered r mem) segment original left right lower upper
      rw [s.balance_preserved mem segment (ordered r mem) (Or.inr hit),s.constrained_update]
      simp only [Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq]
      by_cases cover : constrained runs r a b = true
      · apply Or.inr
        rcases interval with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        · exact (balanced r mem hit _ _ original left right).1 cover
        · apply visibleBalance_eq_zero_of_no_visible_marks
          intro q hq m hm lo hi
          have outside := s.clear q hq m.1 (IsolatedRayPair.point_of_mark hm)
          omega
        · exact (balanced r mem hit _ _ original left right).2 cover
      · exact Or.inl (Bool.eq_false_iff.mpr cover)
  · simpa only [diagram, List.head?_map, Option.map_map, Function.comp_def, forward_update] using heading

private theorem visibleBalance_eq_of_same_visible_marks {r : Run} {a b lo hi : Nat}
    (same : ∀ q ∈ runs, ∀ m ∈ q.marks, visible runs q r m.1 = true →
      (a < m.1 ∧ m.1 < b ↔ lo < m.1 ∧ m.1 < hi)) :
    visibleBalance runs r a b = visibleBalance runs r lo hi := by
  unfold visibleBalance
  congr 1
  apply List.map_congr_left
  intro q hq
  have filtered :
      q.marks.filter (fun m => a < m.1 && m.1 < b && visible runs q r m.1) =
        q.marks.filter (fun m => lo < m.1 && m.1 < hi && visible runs q r m.1) := by
    apply List.filter_congr
    intro m hm
    cases seen : visible runs q r m.1
    · simp [seen]
    · apply Bool.eq_iff_iff.mpr
      simpa [seen,Bool.and_eq_true] using same q hq m hm seen
  simpa only [balanceWhere] using congrArg (fun ms => balance (ms.map Prod.snd)) filtered

/-- A pair can split a gap if the visible rays are all on one side
and coverage of that side implies coverage of the original gap. -/
theorem check_diagram_of_one_sided_visible_marks (checked : check runs = true)
    (before : ∀ r, r ∈ runs → s.selected r = true →
      ∀ p ∈ r.start :: (s.prefixMarks r).map Prod.fst,
        if r.forward then p < s.left else s.right < p)
    (after : ∀ r, r ∈ runs → s.selected r = true →
      ∀ p ∈ (s.suffixMarks r).map Prod.fst ++ [r.finish],
        if r.forward then s.right < p else p < s.left)
    (safe : ∀ r ∈ runs, s.selected r = true → ∀ lo hi,
      (lo,hi) ∈ r.segments → lo < s.left → s.right < hi →
      ((∀ q ∈ runs, ∀ m ∈ q.marks, lo < m.1 → m.1 < s.left → visible runs q r m.1 = false) ∧
        (constrained runs r s.right hi = true → constrained runs r lo hi = true)) ∨
      ((∀ q ∈ runs, ∀ m ∈ q.marks, s.right < m.1 → m.1 < hi → visible runs q r m.1 = false) ∧
        (constrained runs r lo s.left = true → constrained runs r lo hi = true))) :
    check s.diagram = true := by
  apply s.check_diagram_of_split_balances checked before after
  intro r hr hit lo hi original left right
  have apart := s.apart
  rcases safe r hr hit lo hi original left right with ⟨empty,covered⟩ | ⟨empty,covered⟩
  · refine ⟨fun _ => visibleBalance_eq_zero_of_no_visible_marks empty,?_⟩
    intro cover
    rw [visibleBalance_eq_of_same_visible_marks (lo := lo) (hi := hi)]
    · exact balance_of_check checked hr original (covered cover)
    · intro q hq m hm sees
      have clear := s.clear q hq m.1 (IsolatedRayPair.point_of_mark hm)
      have absent : ¬ (lo < m.1 ∧ m.1 < s.left) := fun ⟨a,b⟩ =>
        Bool.false_ne_true ((empty q hq m hm a b).symm.trans sees)
      omega
  · refine ⟨?_,fun _ => visibleBalance_eq_zero_of_no_visible_marks empty⟩
    intro cover
    rw [visibleBalance_eq_of_same_visible_marks (lo := lo) (hi := hi)]
    · exact balance_of_check checked hr original (covered cover)
    · intro q hq m hm sees
      have clear := s.clear q hq m.1 (IsolatedRayPair.point_of_mark hm)
      have absent : ¬ (s.right < m.1 ∧ m.1 < hi) := fun ⟨a,b⟩ =>
        Bool.false_ne_true ((empty q hq m hm a b).symm.trans sees)
      omega

/-- Inserting synchronized opposite rays preserves the check if every
gap split by the pair has no old ray in its interior at any height. -/
theorem check_diagram (checked : check runs = true)
    (before : ∀ r, r ∈ runs → s.selected r = true →
      ∀ p ∈ r.start :: (s.prefixMarks r).map Prod.fst,
        if r.forward then p < s.left else s.right < p)
    (after : ∀ r, r ∈ runs → s.selected r = true →
      ∀ p ∈ (s.suffixMarks r).map Prod.fst ++ [r.finish],
        if r.forward then s.right < p else p < s.left)
    (empty : ∀ r ∈ runs, s.selected r = true → ∀ a b,
      (a,b) ∈ r.segments → a < s.left → s.right < b →
      ∀ q ∈ runs, ∀ m ∈ q.marks, ¬ (a < m.1 ∧ m.1 < b)) :
    check s.diagram = true := by
  apply s.check_diagram_of_split_balances checked before after
  intro r mem hit lo hi original left right
  constructor
  · intro _
    apply visibleBalance_eq_zero_of_no_visible_marks
    intro q hq m hm loM hiM
    exact (empty r mem hit lo hi original left right q hq m hm ⟨loM,hiM.trans (s.apart.trans right)⟩).elim
  · intro _
    apply visibleBalance_eq_zero_of_no_visible_marks
    intro q hq m hm loM hiM
    exact (empty r mem hit lo hi original left right q hq m hm ⟨(left.trans s.apart).trans loM,hiM⟩).elim

private theorem length_update (r : Run) :
    (s.update r).marks.length % 2 = r.marks.length % 2 := by
  cases hit : s.selected r
  · rw [s.update_of_not_selected r hit]
  · have two : (s.added r).length = 2 := by cases h : r.forward <;> simp [added,h]
    simp only [update, hit, ↓reduceIte, List.length_append, two]
    have len := congrArg List.length (s.read r)
    simp only [List.length_append] at len
    omega

/-- The number of gaps in preceding runs changes by an even amount. -/
theorem preceding_gaps_parity (before : List Run) :
    (((before.map s.update).flatMap
      (fun r => (r.points.zip r.points.tail).map (r.height, ·))).length % 2) =
    ((before.flatMap (fun r => (r.points.zip r.points.tail).map (r.height, ·))).length % 2) := by
  have count (r : Run) :
      ((r.points.zip r.points.tail).map (r.height, ·)).length = r.marks.length + 1 := by
    simp [Run.points]
  induction before with
  | nil => rfl
  | cons r before ih =>
    simp only [List.map_cons, List.flatMap_cons, List.length_append, count]
    have h := s.length_update r
    omega

/-- At a selected run, the indexed left inserted marker has the old
window gap index, with one extra letter on a leftward run. -/
theorem word_at_left_marker {before after : List Run} {r : Run}
    (atRun : runs = before ++ r :: after) (hit : s.selected r = true) :
    let base := ((before.map s.update).flatMap
      (fun q => (q.points.zip q.points.tail).map (q.height, ·))).length
    let k := base + (s.prefixMarks r).length + if r.forward then 0 else 1
    (word s.diagram)[k]? = some .north ∧ (junctionAbscissas s.diagram)[k]? = some s.left := by
  let count (q : Run) := ((q.points.zip q.points.tail).map (q.height, ·)).length
  have len (q : Run) : count q = q.marks.length + 1 := by
    simp [count, Run.points]
  have marker (pre post : List Run) (v : Run) (m : Nat) (c : Nat) (j : Junction)
      (read : (IsolatedRayPair.markWord v.marks)[m]? = some j)
      (atMark : (v.marks.map Prod.fst)[m]? = some c) :
      let k := (pre.map count).sum + m
      (word (pre ++ v :: post))[k]? = some j ∧
        (junctionAbscissas (pre ++ v :: post))[k]? = some c := by
    have within : m < v.marks.length := by
      have valid := List.getElem?_eq_some_iff.mp atMark
      simpa using valid.choose
    induction pre with
    | nil =>
      simp only [List.map_nil,List.sum_nil,Nat.zero_add,List.nil_append]
      simp only [IsolatedRayPair.word_cons, junctionAbscissas]
      have tags : m < (IsolatedRayPair.markWord v.marks).length := by
        simpa [IsolatedRayPair.markWord] using within
      have coords : m < (v.marks.map Prod.fst).length := by simpa using within
      rw [List.append_assoc,List.append_assoc,List.getElem?_append_left tags,List.getElem?_append_left coords]
      exact ⟨read,atMark⟩
    | cons p pre ih =>
      let k := (pre.map count).sum + m
      let tail := pre ++ v :: post
      have data : tail ≠ [] := by simp [tail]
      have remove {α : Type} (xs : List α) (a : α) (ys : List α) :
          (xs ++ [a] ++ ys)[xs.length+1+k]? = ys[k]? := by
        rw [List.getElem?_append_right (by simp)]
        simp
      obtain ⟨a,rest,eq⟩ := List.exists_cons_of_ne_nil data
      have lab : word (p :: tail) =
          IsolatedRayPair.markWord p.marks ++ [if a.height < p.height then .east else .west] ++
            word tail := by rw [eq]; rfl
      have coordinates : junctionAbscissas (p :: tail) =
          p.marks.map Prod.fst ++ [p.finish] ++ junctionAbscissas tail := by rw [eq]; rfl
      change (word (p :: tail))[count p + (pre.map count).sum + m]? = some j ∧
        (junctionAbscissas (p :: tail))[count p + (pre.map count).sum + m]? = some c
      rw [lab, coordinates, len, Nat.add_assoc]
      have a := remove (IsolatedRayPair.markWord p.marks)
        (if a.height < p.height then Junction.east else .west) (word tail)
      have b := remove (p.marks.map Prod.fst) p.finish (junctionAbscissas tail)
      rw [show (IsolatedRayPair.markWord p.marks).length = p.marks.length by simp [IsolatedRayPair.markWord]] at a
      rw [List.length_map] at b
      rw [a,b]
      exact ih
  have mapLen (xs : List Run) : (xs.flatMap (fun r => (r.points.zip r.points.tail).map (r.height, ·))).length =
      (xs.map count).sum := by simp [List.length_flatMap,count]
  dsimp only
  rw [mapLen, show s.diagram = before.map s.update ++ s.update r :: after.map s.update by
    simp [diagram,atRun]]
  rw [Nat.add_assoc]
  apply marker
  · simp only [update, hit, ↓reduceIte, IsolatedRayPair.markWord, List.map_append, List.append_assoc]
    rw [List.getElem?_append_right (by simp)]
    simp only [List.length_map,Nat.add_sub_cancel_left]
    cases h : r.forward <;> simp [added,h]
  · simp only [update, hit, ↓reduceIte, List.map_append, List.append_assoc]
    rw [List.getElem?_append_right (by simp)]
    simp only [List.length_map,Nat.add_sub_cancel_left]
    cases h : r.forward <;> simp [added,h]

/-- Insert the pair into a specified clear window on each selected run. -/
def atWindow (p q : Nat) (apart : p < q) (ceiling : Nat)
    (clear : ∀ r ∈ runs, ∀ a ∈ r.points, a < p ∨ q < a) : AlignedRayPair runs where
  left := p
  right := q
  apart := apart
  ceiling := ceiling
  clear := clear
  prefixMarks r := r.marks.takeWhile (fun m => if r.forward then m.1 < p else q < m.1)
  suffixMarks r := r.marks.dropWhile (fun m => if r.forward then m.1 < p else q < m.1)
  read _ := List.takeWhile_append_dropWhile.symm

private theorem marks_after_dropWhile {ms : List Mark} {pred : Mark → Bool}
    (ordered : ms.Pairwise (fun a b => pred a = false → pred b = false)) :
    ∀ m ∈ ms.dropWhile pred, pred m = false := by
  induction ms with
  | nil => simp
  | cons a rest ih =>
    cases take : pred a
    · simp only [List.dropWhile_cons, take, Bool.false_eq_true, ↓reduceIte]
      intro m mem
      rcases List.mem_cons.mp mem with rfl | later
      · exact take
      · exact (List.pairwise_cons.mp ordered).1 m later take
    · simpa only [List.dropWhile_cons,take,↓reduceIte] using ih (List.pairwise_cons.mp ordered).2

theorem window_bounds (checked : check runs = true) (p q : Nat) (apart : p < q) (ceiling : Nat)
    (clear : ∀ r ∈ runs, ∀ a ∈ r.points, a < p ∨ q < a)
    {r : Run} (mem : r ∈ runs) (hit : (atWindow p q apart ceiling clear).selected r = true) :
    let s := atWindow p q apart ceiling clear
    (∀ a ∈ r.start :: (s.prefixMarks r).map Prod.fst, if r.forward then a < p else q < a) ∧
    (∀ a ∈ (s.suffixMarks r).map Prod.fst ++ [r.finish], if r.forward then q < a else a < p) := by
  let preceding (m : Mark) : Bool := if r.forward then m.1 < p else q < m.1
  have reaches : r.left ≤ p ∧ p ≤ r.right := by
    have cov := (Bool.and_eq_true_iff.mp hit).2
    change (decide (r.left ≤ p) && decide (p ≤ r.right)) = true at cov
    obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp cov
    exact ⟨of_decide_eq_true left,of_decide_eq_true right⟩
  have start := clear r mem r.start (by simp [Run.points])
  have finish := clear r mem r.finish (by simp [Run.points])
  have starts : if r.forward then r.start < p else q < r.start := by
    cases direction : r.forward
    · have cmp : r.finish ≤ r.start := by simpa [Run.forward] using direction
      simp [Run.left,Run.right,min_eq_right cmp,max_eq_left cmp] at reaches ⊢
      omega
    · have cmp : r.start < r.finish := by simpa [Run.forward] using direction
      simp [Run.left,Run.right,min_eq_left cmp.le,max_eq_right cmp.le] at reaches ⊢
      omega
  have finishes : if r.forward then q < r.finish else r.finish < p := by
    cases direction : r.forward
    · have cmp : r.finish ≤ r.start := by simpa [Run.forward] using direction
      simp [Run.left,Run.right,min_eq_right cmp,max_eq_left cmp] at reaches ⊢
      omega
    · have cmp : r.start < r.finish := by simpa [Run.forward] using direction
      simp [Run.left,Run.right,min_eq_left cmp.le,max_eq_right cmp.le] at reaches ⊢
      omega
  have monotone : r.marks.Pairwise (fun a b => preceding a = false → preceding b = false) := by
    apply (Run.marks_in_traversal_order (List.all_eq_true.mp (ordered_of_check checked) r mem)).imp
    intro a b ordered early
    cases direction : r.forward <;> simp [preceding,direction] at ordered early ⊢ <;> omega
  constructor
  · intro a ha
    rcases List.mem_cons.mp ha with rfl | later
    · exact starts
    · obtain ⟨m,member,rfl⟩ := List.mem_map.mp later
      have eq := List.mem_takeWhile_imp (p := preceding) member
      cases direction : r.forward <;> simpa [preceding,direction] using eq
  · intro a ha
    rcases List.mem_append.mp ha with earlier | ending
    · obtain ⟨m,member,rfl⟩ := List.mem_map.mp earlier
      have after := marks_after_dropWhile monotone m member
      have old : m ∈ r.marks := by
        have read := (atWindow p q apart ceiling clear).read r
        rw [read]
        exact List.mem_append_right _ member
      have outside := clear r mem m.1 (IsolatedRayPair.point_of_mark old)
      cases direction : r.forward <;> simp [preceding,direction] at after ⊢ <;> omega
    · obtain rfl := List.mem_singleton.mp ending
      exact finishes

private theorem index_at_point_split (pre : List Nat) (a b : Nat) (post : List Nat) :
    let xs := pre ++ a :: b :: post
    (xs.zip xs.tail)[pre.length]? = some (a,b) := by
  induction pre with
  | nil => rfl
  | cons p pre ih =>
    cases pre <;> exact ih

/-- The original gap split by a selected pair has traversal index
equal to the number of preceding gaps plus the prefix marker count. -/
theorem old_gap_index {before after : List Run} {r : Run} (atRun : runs = before ++ r :: after)
    (lo : ∀ a ∈ r.start :: (s.prefixMarks r).map Prod.fst,
        if r.forward then a < s.left else s.right < a)
    (hi : ∀ a ∈ (s.suffixMarks r).map Prod.fst ++ [r.finish],
        if r.forward then s.right < a else a < s.left) :
    let k := (before.flatMap (fun q => (q.points.zip q.points.tail).map (q.height, ·))).length +
      (s.prefixMarks r).length
    ∃ a b, (if r.forward then a < s.left ∧ s.right < b else b < s.left ∧ s.right < a) ∧
      (runs.flatMap (fun q => (q.points.zip q.points.tail).map (q.height, ·)))[k]? =
        some (r.height,a,b) := by
  let initial := r.start :: (s.prefixMarks r).map Prod.fst
  let final := (s.suffixMarks r).map Prod.fst ++ [r.finish]
  have initialNonempty : initial ≠ [] := by simp [initial]
  have finalNonempty : final ≠ [] := by simp [final]
  let a := initial.getLast initialNonempty
  obtain ⟨b, rest, eq⟩ := List.exists_cons_of_ne_nil finalNonempty
  have ha : a ∈ initial := List.getLast_mem initialNonempty
  have hb : b ∈ final := eq.symm ▸ List.mem_cons_self
  have split : r.points = initial.dropLast ++ a :: b :: rest := by
    have points : r.points = initial ++ final := by
      simp [Run.points, initial, final, s.read r, List.map_append, List.append_assoc]
    rw [points, eq]
    conv_lhs => rw [← List.dropLast_append_getLast initialNonempty]
    simp only [List.append_assoc,List.singleton_append,a]
  have length : initial.dropLast.length = (s.prefixMarks r).length := by simp [initial]
  have label := index_at_point_split initial.dropLast a b rest
  have data :
      ((r.points.zip r.points.tail).map (r.height, ·))[(s.prefixMarks r).length]? =
        some (r.height,a,b) := by
    rw [List.getElem?_map, ← length, split]
    dsimp only at label
    rw [label]
    rfl
  have beforeSide := lo a ha
  have afterSide := hi b hb
  refine ⟨a,b,?_,?_⟩
  · cases h : r.forward <;> simp [h] at beforeSide afterSide ⊢
    · exact ⟨afterSide,beforeSide⟩
    · exact ⟨beforeSide,afterSide⟩
  · rw [congrArg (List.flatMap (fun q => (q.points.zip q.points.tail).map (q.height, ·))) atRun]
    simp only [List.flatMap_append, List.flatMap_cons]
    rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
    rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp data).choose]
    exact data

end AlignedRayPair


end MapFolding.RayDiagram
