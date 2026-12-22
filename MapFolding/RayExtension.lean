import MapFolding.RayNormalization
import MapFolding.RaySplice
import MapFolding.RayReversal

/-! Extending a free endpoint of a highest run into exposed space
removes the balance constraint on the terminal segment. -/

namespace MapFolding.RayDiagram

open RayMatching

/-- Move the final endpoint of one run while retaining its markers. -/
def Run.withFinish (r : Run) (finish : Nat) : Run :=
  {r with finish}

private def finishMap (r : Run) (finish x : Nat) : Nat :=
  if x = r.finish then finish else x

private theorem Run.point_before_finish {r : Run} (ordered : r.wellOrdered = true)
    {x : Nat} (mem : x ∈ r.points) (other : x ≠ r.finish) :
    if r.forward then x < r.finish else r.finish < x := by
  rcases List.mem_cons.mp mem with rfl | afterStart
  · cases heading : r.forward
    · have notLt : ¬ r.start < r.finish := by simpa [Run.forward] using heading
      exact lt_of_le_of_ne (Nat.le_of_not_gt notLt) (r.start_ne_finish ordered).symm
    · simpa [Run.forward] using heading
  · rcases List.mem_append.mp afterStart with mark | terminal
    · obtain ⟨m, atM, rfl⟩ := List.mem_map.mp mark
      have inside := r.mark_inside ordered atM
      cases heading : r.forward
      · have le : r.finish ≤ r.start := by simpa [Run.forward] using heading
        simpa [Run.left, min_eq_right le] using inside.1
      · have le : r.start ≤ r.finish := (show r.start < r.finish by simpa [Run.forward] using heading).le
        simpa [Run.right, max_eq_right le] using inside.2
    · exact (other (List.mem_singleton.mp terminal)).elim

private theorem finishMap_order_of_clear_finish {r : Run} (ordered : r.wellOrdered = true) {finish : Nat}
    (after : ∀ x ∈ r.points, x ≠ r.finish → if r.forward then x < finish else finish < x) :
    CoordinateOrder [r] (finishMap r finish) id := by
  refine ⟨?_, fun _ _ => Iff.rfl⟩
  intro x y hx hy
  have hx' : x ∈ r.points := by simpa [abscissas] using hx
  have hy' : y ∈ r.points := by simpa [abscissas] using hy
  by_cases atX : x = r.finish <;> by_cases atY : y = r.finish
  · simp [finishMap, atX, atY]
  · have h := r.point_before_finish ordered hy' atY
    have h' := after y hy' atY
    cases heading : r.forward <;> simp [heading] at h h' <;> simp [finishMap,atX,atY] <;> omega
  · have h := r.point_before_finish ordered hx' atX
    have h' := after x hx' atX
    cases heading : r.forward <;> simp [heading] at h h' <;> simp [finishMap,atX,atY] <;> omega
  · simp [finishMap, atX, atY]

private theorem finishMap_order {r : Run} (ordered : r.wellOrdered = true) {finish : Nat}
    (outward : if r.forward then r.finish ≤ finish else finish ≤ r.finish) :
    CoordinateOrder [r] (finishMap r finish) id := by
  apply finishMap_order_of_clear_finish ordered
  intro x mem ne
  have h := r.point_before_finish ordered mem ne
  cases face : r.forward <;> simp only [face,Bool.false_eq_true,↓reduceIte] at h outward ⊢ <;> omega

private theorem withFinish_reindex {r : Run} (ordered : r.wellOrdered = true) (finish : Nat) :
    r.reindex (finishMap r finish) id = r.withFinish finish := by
  have marks : r.marks.map (fun m : Mark => (finishMap r finish m.1, m.2)) = r.marks := by
    conv_rhs => rw [← List.map_id r.marks]
    apply List.map_congr_left
    intro m hm
    have bounds := r.mark_inside ordered hm
    have notAt : m.1 ≠ r.finish := by
      intro eq
      rw [eq] at bounds
      have h := le_total r.start r.finish
      rcases h with h | h
      · exact (Nat.lt_irrefl r.finish) (by simpa [Run.right, max_eq_right h] using bounds.2)
      · exact (Nat.lt_irrefl r.finish) (by simpa [Run.left, min_eq_right h] using bounds.1)
    simp [finishMap, notAt]
  change (⟨finishMap r finish r.start, finishMap r finish r.finish, r.height,
    r.marks.map (fun m : Mark => (finishMap r finish m.1, m.2))⟩ : Run) =
    ⟨r.start, finish, r.height, r.marks⟩
  rw [marks]
  simp [finishMap, r.start_ne_finish ordered]

private theorem withFinish_forward {r : Run} (ordered : r.wellOrdered = true) {finish : Nat}
    (outward : if r.forward then r.finish ≤ finish else finish ≤ r.finish) :
    (r.withFinish finish).forward = r.forward := by
  have ne := r.start_ne_finish ordered
  cases heading : r.forward
  · have orig : ¬ r.start < r.finish := of_decide_eq_false heading
    have move : finish ≤ r.finish := by simpa only [heading, Bool.false_eq_true, ↓reduceIte] using outward
    change decide (r.start < finish) = false
    exact decide_eq_false (by omega)
  · have orig : r.start < r.finish := of_decide_eq_true heading
    have move : r.finish ≤ finish := by simpa only [heading, ↓reduceIte] using outward
    change decide (r.start < finish) = true
    exact decide_eq_true (orig.trans_le move)

private theorem withFinish_ordered {r : Run} (ordered : r.wellOrdered = true) {finish : Nat}
    (outward : if r.forward then r.finish ≤ finish else finish ≤ r.finish) :
    (r.withFinish finish).wellOrdered = true := by
  rw [← withFinish_reindex ordered finish, (finishMap_order ordered outward).wellOrdered List.mem_cons_self]
  exact ordered

private theorem visible_without_highest (past : List Run) {last low high : Run} {x : Nat}
    (bound : high.height ≤ last.height) :
    visible (past ++ [last]) low high x = visible past low high x := by
  simp [visible, List.any_append, Nat.not_lt_of_ge bound]

private theorem visibleBalance_without_highest (past : List Run) {last high : Run} (a b : Nat)
    (bound : high.height ≤ last.height) :
    visibleBalance (past ++ [last]) high a b = visibleBalance past high a b := by
  unfold visibleBalance
  simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    visible_without_highest past bound, Int.add_zero]
  have empty : (last.marks.filter
      (fun (x, _) => a < x && x < b && visible past last high x)) = [] := by
    apply List.filter_eq_nil_iff.mpr
    rintro ⟨x, m⟩ _
    simp [visible, Nat.not_lt_of_ge bound]
  simp [balanceWhere, empty, balance]

private theorem constrained_without_highest (past : List Run) {last high : Run} (a b : Nat)
    (bound : high.height ≤ last.height) :
    constrained (past ++ [last]) high a b = constrained past high a b := by
  apply Bool.eq_iff_iff.mpr
  rw [constrained_iff, constrained_iff]
  constructor
  · intro cover x lo hi
    obtain ⟨q, hq, low, rest⟩ := cover x lo hi
    rcases List.mem_append.mp hq with old | same
    · exact ⟨q, old, low, rest⟩
    · cases List.mem_singleton.mp same
      exact (low.not_ge bound).elim
  · intro cover x lo hi
    obtain ⟨q, hq, rest⟩ := cover x lo hi
    exact ⟨q, List.mem_append_left _ hq, rest⟩

private theorem constrained_finish (past : List Run) (r : Run) (finish a b : Nat) :
    constrained past (r.withFinish finish) a b = constrained past r a b := by
  apply Bool.eq_iff_iff.mpr
  simp only [constrained_iff, Run.withFinish]

private theorem visibleBalance_finish (past : List Run) {r : Run} {finish a b : Nat}
    (inBoth : ∀ x, a < x → x < b → (r.withFinish finish).covers x = r.covers x) :
    visibleBalance past (r.withFinish finish) a b = visibleBalance past r a b := by
  unfold visibleBalance
  apply congrArg List.sum
  apply List.map_congr_left
  intro low _
  unfold balanceWhere
  apply congrArg balance
  apply congrArg (List.map Prod.snd)
  apply List.filter_congr
  rintro ⟨x,m⟩ _
  by_cases lo : a < x <;> by_cases hi : x < b <;>
    simp [lo, hi]
  unfold visible
  rw [inBoth x lo hi]
  rfl

private theorem terminal_unconstrained (past : List Run) {r : Run} {finish : Nat}
    (ordered : r.wellOrdered = true)
    (outward : if r.forward then r.finish ≤ finish else finish ≤ r.finish)
    (exposed : ∀ s ∈ past, if r.forward then s.right < finish else finish < s.left)
    {a b : Nat} (seg : (a, b) ∈ (r.withFinish finish).segments)
    (terminal : a = finish ∨ b = finish) :
    constrained (past ++ [r.withFinish finish]) (r.withFinish finish) a b = false := by
  have newOrdered := withFinish_ordered ordered outward
  have newHeading := withFinish_forward ordered outward
  have nonempty : a < b := Run.segment_lt newOrdered seg
  obtain ⟨pa, pb⟩ := Run.segment_endpoints_mem seg
  apply Bool.eq_false_iff.mpr
  intro constrained
  have cover := (constrained_iff _ _ _ _).mp constrained
  cases heading : (r.withFinish finish).forward
  · have face : r.forward = false := newHeading.symm.trans heading
    have startGe : finish ≤ r.start := Nat.le_of_not_gt (of_decide_eq_false heading)
    have atA : a = finish := by
      refine terminal.resolve_right ?_
      intro atB
      have bound := (Run.point_between_edges newOrdered pa).1
      change min r.start finish ≤ a at bound
      rw [min_eq_right startGe] at bound
      omega
    obtain ⟨s, mem, low, reaches, _⟩ := cover finish (by rw [atA]) (atA ▸ nonempty)
    rcases List.mem_append.mp mem with before | last
    · exact (show ¬ s.left ≤ finish from by simpa [face] using exposed s before) reaches
    · exact (lt_irrefl _ (List.mem_singleton.mp last ▸ low)).elim
  · have face : r.forward = true := newHeading.symm.trans heading
    have startLt : r.start < finish := of_decide_eq_true heading
    have atB : b = finish := by
      refine terminal.resolve_left ?_
      intro atA
      have bound := (Run.point_between_edges newOrdered pb).2
      change b ≤ max r.start finish at bound
      rw [max_eq_right startLt.le] at bound
      omega
    obtain ⟨s, mem, low, _, reaches⟩ := cover (finish - 1) (by omega) (by omega)
    rcases List.mem_append.mp mem with before | last
    · have below : s.right < finish := by simpa [face] using exposed s before
      omega
    · exact (lt_irrefl _ (List.mem_singleton.mp last ▸ low)).elim

/-- All constrained segments balance, except possibly the segment that
ends at the free final endpoint. -/
def BalancedAwayFromFinish (past : List Run) (r : Run) : Prop :=
  (∀ s ∈ past, ∀ a b, (a,b) ∈ s.segments →
    constrained (past ++ [r]) s a b = true → visibleBalance (past ++ [r]) s a b = 0) ∧
  (∀ a b, (a,b) ∈ r.segments → a ≠ r.finish → b ≠ r.finish →
    constrained (past ++ [r]) r a b = true → visibleBalance (past ++ [r]) r a b = 0)

private theorem balancedSegments_withFinish_of_terminal_balance {past : List Run} {r : Run} {finish : Nat}
    (ordered : r.wellOrdered = true)
    (highest : ∀ s ∈ past, s.height ≤ r.height)
    (coordinates : CoordinateOrder [r] (finishMap r finish) id)
    (balanced : BalancedAwayFromFinish past r)
    (terminal : ∀ a b, (a,b) ∈ (r.withFinish finish).segments → a = finish ∨ b = finish →
      constrained (past ++ [r.withFinish finish]) (r.withFinish finish) a b = true →
      visibleBalance (past ++ [r.withFinish finish]) (r.withFinish finish) a b = 0) :
    balancedSegments (past ++ [r.withFinish finish]) = true := by
  have newOrdered : (r.withFinish finish).wellOrdered = true := by
    rw [← withFinish_reindex ordered finish,coordinates.wellOrdered List.mem_cons_self]
    exact ordered
  have newSegments : (r.withFinish finish).segments =
      r.segments.map (fun (a,b) => (finishMap r finish a,finishMap r finish b)) := by
    rw [← withFinish_reindex ordered finish]
    exact coordinates.segments List.mem_cons_self
  simp only [balancedSegments, List.all_eq_true]
  intro s hs
  rintro ⟨a,b⟩ segment
  by_cases covered : constrained (past ++ [r.withFinish finish]) s a b = true
  · have balance : visibleBalance (past ++ [r.withFinish finish]) s a b = 0 := by
      rcases List.mem_append.mp hs with old | last
      · have height := highest s old
        have oldCover : constrained (past ++ [r]) s a b = true := by
          rw [constrained_without_highest (last := r) past a b height,
            ← constrained_without_highest (last := r.withFinish finish) past a b height]
          exact covered
        rw [visibleBalance_without_highest (last := r.withFinish finish) past a b height,
          ← visibleBalance_without_highest (last := r) past a b height]
        exact balanced.1 s old a b segment oldCover
      · obtain rfl := List.mem_singleton.mp last
        by_cases boundary : a = finish ∨ b = finish
        · exact terminal a b segment boundary covered
        have away := not_or.mp boundary
        rw [newSegments] at segment
        obtain ⟨⟨a', b'⟩, old, eq⟩ := List.mem_map.mp segment
        have ha : a' ≠ r.finish := by
          intro h
          exact away.1 (by simpa [finishMap, h] using congrArg Prod.fst eq |>.symm)
        have hb : b' ≠ r.finish := by
          intro h
          exact away.2 (by simpa [finishMap, h] using congrArg Prod.snd eq |>.symm)
        have same : (a', b') = (a, b) := by simpa [finishMap, ha, hb] using eq
        obtain ⟨sameA, sameB⟩ := Prod.mk.inj same
        subst a' b'
        have oldCover : constrained (past ++ [r]) r a b = true := by
          rw [constrained_without_highest (last := r) past a b le_rfl,
            ← constrained_finish past r finish a b,
            ← constrained_without_highest (last := r.withFinish finish) past a b le_rfl]
          exact covered
        have both (x : Nat) (lo : a < x) (hi : x < b) :
            (r.withFinish finish).covers x = r.covers x := by
          obtain ⟨oldA, oldB⟩ := Run.segment_endpoints_mem old
          have oldLo := (Run.point_between_edges ordered oldA).1.trans lo.le
          have oldHi := hi.le.trans (Run.point_between_edges ordered oldB).2
          obtain ⟨newA, newB⟩ := Run.segment_endpoints_mem (show (a,b) ∈ (r.withFinish finish).segments by
            rw [newSegments]
            exact List.mem_map.mpr ⟨(a,b), old, by simp [finishMap, ha, hb]⟩)
          have newLo := (Run.point_between_edges newOrdered newA).1.trans lo.le
          have newHi := hi.le.trans (Run.point_between_edges newOrdered newB).2
          simp [Run.covers, oldLo, oldHi, newLo, newHi]
        rw [visibleBalance_without_highest (last := r.withFinish finish) past a b le_rfl,
          visibleBalance_finish past both, ← visibleBalance_without_highest (last := r) past a b le_rfl]
        exact balanced.2 a b old ha hb oldCover
    simp [covered, balance]
  · simp [show constrained (past ++ [r.withFinish finish]) s a b = false from Bool.eq_false_iff.mpr covered]

/-- Stretching the final segment of a highest run to an exposed
abscissa makes it unconstrained and preserves balance elsewhere. -/
theorem balancedSegments_extend_finish {past : List Run} {r : Run} {finish : Nat}
    (ordered : r.wellOrdered = true)
    (highest : ∀ s ∈ past, s.height ≤ r.height)
    (outward : if r.forward then r.finish ≤ finish else finish ≤ r.finish)
    (exposed : ∀ s ∈ past, if r.forward then s.right < finish else finish < s.left)
    (balanced : BalancedAwayFromFinish past r) :
    balancedSegments (past ++ [r.withFinish finish]) = true := by
  apply balancedSegments_withFinish_of_terminal_balance ordered highest (finishMap_order ordered outward) balanced
  intro a b segment boundary covered
  exact Bool.noConfusion ((terminal_unconstrained past ordered outward exposed segment boundary).symm.trans covered)

private theorem matchingRays_withFinish {past : List Run} {r : Run} (finish : Nat)
    (highest : ∀ s ∈ past, s.height ≤ r.height) :
    matchingRays (past ++ [r.withFinish finish]) = matchingRays (past ++ [r]) := by
  have removeLast (high last : Run) (bound : high.height ≤ last.height) :
      (high.marks.all fun mark => (past ++ [last]).all fun low =>
        if low.height < high.height && low.covers mark.1 then low.marks.contains mark else true) =
      (high.marks.all fun mark => past.all fun low =>
        if low.height < high.height && low.covers mark.1 then low.marks.contains mark else true) := by
    simp [List.all_append, Nat.not_lt_of_ge bound]
  unfold matchingRays
  conv_lhs => rw [List.all_append]
  conv_rhs => rw [List.all_append]
  simp only [List.all_cons, List.all_nil, Bool.and_true]
  rw [removeLast (r.withFinish finish) (r.withFinish finish) le_rfl, removeLast r r le_rfl]
  congr 1
  apply Bool.eq_iff_iff.mpr
  rw [List.all_eq_true, List.all_eq_true]
  have equal (s : Run) (hs : s ∈ past) :
      (s.marks.all fun mark => (past ++ [r.withFinish finish]).all fun low =>
        if low.height < s.height && low.covers mark.1 then low.marks.contains mark else true) =
      (s.marks.all fun mark => (past ++ [r]).all fun low =>
        if low.height < s.height && low.covers mark.1 then low.marks.contains mark else true) := by
    rw [removeLast s (r.withFinish finish) (highest s hs), removeLast s r (highest s hs)]
  exact ⟨fun h s hs => equal s hs ▸ h s hs, fun h s hs => (equal s hs).symm ▸ h s hs⟩

private theorem zip_tail_snoc {α : Type*} (past : List α) (r : α) :
    (past ++ [r]).zip (past ++ [r]).tail =
      past.zip past.tail ++ past.getLast?.toList.map (fun s => (s,r)) := by
  induction past with
  | nil => rfl
  | cons s rest ih =>
    cases rest with
    | nil => rfl
    | cons t rest =>
      simpa [List.getLast?_cons_cons] using congrArg (List.cons (s,t)) ih

private theorem joins_without_highest (past : List Run) (a b last : Run)
    (bound : max a.height b.height ≤ last.height) :
    joins (past ++ [last]) a b = joins past a b := by
  simp only [joins, List.all_append, List.all_cons, List.all_nil, Bool.and_true,
    show ¬ (min a.height b.height < last.height ∧ last.height < max a.height b.height) from
      fun h => (Nat.not_lt_of_ge bound) h.2,
    decide_false, Bool.false_and, Bool.not_false]

private theorem joins_withFinish_of_forward {past : List Run} {r : Run} {finish : Nat}
    (highest : ∀ s ∈ past, s.height ≤ r.height)
    (heading : (r.withFinish finish).forward = r.forward) :
    ((past ++ [r.withFinish finish]).zip (past ++ [r.withFinish finish]).tail).all
        (fun (a,b) => joins (past ++ [r.withFinish finish]) a b) =
      ((past ++ [r]).zip (past ++ [r]).tail).all (fun (a,b) => joins (past ++ [r]) a b) := by
  rw [zip_tail_snoc, zip_tail_snoc]
  simp only [List.all_append, List.all_map]
  have old (a b : Run) (mem : (a, b) ∈ past.zip past.tail) :
      joins (past ++ [r.withFinish finish]) a b = joins (past ++ [r]) a b := by
    have bound := max_le (highest a (List.of_mem_zip mem).1)
      (highest b (List.mem_of_mem_tail (List.of_mem_zip mem).2))
    rw [joins_without_highest past a b (r.withFinish finish) bound,
      joins_without_highest past a b r bound]
  have endPair (s : Run) (mem : s ∈ past) :
      joins (past ++ [r.withFinish finish]) s (r.withFinish finish) =
        joins (past ++ [r]) s r := by
    have bound := max_le (highest s mem) (show r.height ≤ r.height from le_rfl)
    rw [joins_without_highest past s (r.withFinish finish) (r.withFinish finish) bound,
      joins_without_highest past s r r bound]
    unfold joins
    change (s.finish == r.start && s.forward != (r.withFinish finish).forward && _) = _
    rw [heading]
    rfl
  congr 1
  · apply Bool.eq_iff_iff.mpr
    simp only [List.all_eq_true]
    exact ⟨fun h ⟨a,b⟩ mem => old a b mem ▸ h (a,b) mem,
      fun h ⟨a,b⟩ mem => (old a b mem).symm ▸ h (a,b) mem⟩
  · cases last : past.getLast? with
    | none => rfl
    | some s => simpa using endPair s (List.mem_of_getLast? last)

private theorem joins_withFinish_of_smaller_cover {past : List Run} {r : Run} {finish : Nat}
    (heading : (r.withFinish finish).forward = r.forward)
    (cover : ∀ x, (r.withFinish finish).covers x = true → r.covers x = true)
    (joined : ((past ++ [r]).zip (past ++ [r]).tail).all
      (fun (a,b) => joins (past ++ [r]) a b) = true) :
    ((past ++ [r.withFinish finish]).zip (past ++ [r.withFinish finish]).tail).all
      (fun (a,b) => joins (past ++ [r.withFinish finish]) a b) = true := by
  let short := r.withFinish finish
  rw [zip_tail_snoc] at joined ⊢
  simp only [List.all_append, Bool.and_eq_true, List.all_map] at joined ⊢
  have connectors (a b : Run) :
      ((past ++ [r]).all fun c =>
        !(decide (min a.height b.height < c.height ∧ c.height < max a.height b.height)
          && c.covers a.finish)) = true →
      ((past ++ [short]).all fun c =>
        !(decide (min a.height b.height < c.height ∧ c.height < max a.height b.height)
          && c.covers a.finish)) = true := by
    simp only [List.all_append, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, Bool.not_eq_true']
    intro ⟨rest, last⟩
    refine ⟨rest, ?_⟩
    by_contra! crosses
    have eq := Bool.eq_true_of_not_eq_false crosses
    have ⟨between, covers⟩ := Bool.and_eq_true_iff.mp eq
    exact Bool.noConfusion (last.symm.trans (Bool.and_eq_true_iff.mpr ⟨between, cover _ covers⟩))
  constructor
  · apply List.all_eq_true.mpr
    rintro ⟨a,b⟩ mem
    have good := List.all_eq_true.mp joined.1 _ mem
    simp only [joins, Bool.and_eq_true] at good ⊢
    exact ⟨good.1, connectors a b good.2⟩
  · cases last : past.getLast? with
    | none => simp
    | some a =>
      have good : joins (past ++ [r]) a r = true := by simpa [last] using joined.2
      have stays : joins (past ++ [short]) a short = true := by
        simp only [joins, Bool.and_eq_true] at good ⊢
        refine ⟨⟨good.1.1, ?_⟩, ?_⟩
        · rw [show short.forward = r.forward from heading]
          exact good.1.2
        · exact connectors a r good.2
      simpa using stays

private theorem joins_withFinish {past : List Run} {r : Run} {finish : Nat}
    (ordered : r.wellOrdered = true)
    (highest : ∀ s ∈ past, s.height ≤ r.height)
    (outward : if r.forward then r.finish ≤ finish else finish ≤ r.finish) :
    ((past ++ [r.withFinish finish]).zip (past ++ [r.withFinish finish]).tail).all
        (fun (a,b) => joins (past ++ [r.withFinish finish]) a b) =
      ((past ++ [r]).zip (past ++ [r]).tail).all (fun (a,b) => joins (past ++ [r]) a b) := by
  exact joins_withFinish_of_forward highest (withFinish_forward ordered outward)

private def earlierStations (past : List Run) (r : Run) : List Nat :=
  if past.isEmpty then [r.start] else stationAbscissas past

private theorem stationAbscissas_snoc (past : List Run) (r : Run) :
    stationAbscissas (past ++ [r]) = earlierStations past r ++ [r.finish] := by
  cases past <;> simp [stationAbscissas, earlierStations]

private theorem finish_not_earlierStations {past : List Run} {r : Run} {finish : Nat}
    (ordered : r.wellOrdered = true) (pastOrdered : ∀ s ∈ past, s.wellOrdered = true)
    (outward : if r.forward then r.finish ≤ finish else finish ≤ r.finish)
    (exposed : ∀ s ∈ past, if r.forward then s.right < finish else finish < s.left) :
    finish ∉ earlierStations past r := by
  have apart (s : Run) (hs : s ∈ past) {x : Nat} (hx : x ∈ s.points) : finish ≠ x := by
    have bounds := s.point_between_edges (pastOrdered s hs) hx
    have beyond := exposed s hs
    cases heading : r.forward <;> simp [heading] at beyond <;> omega
  intro mem
  cases past with
  | nil =>
    have same : finish = r.start := by simpa [earlierStations] using mem
    exact (r.withFinish finish).start_ne_finish (withFinish_ordered ordered outward) same.symm
  | cons s rest =>
    change finish ∈ s.start :: (s :: rest).map Run.finish at mem
    rcases List.mem_cons.mp mem with start | terminal
    · exact apart s List.mem_cons_self List.mem_cons_self start
    · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp terminal
      exact apart t ht (by simp [Run.points]) rfl

private theorem simpleCenterline_withFinish_of_clear_finish {past : List Run} {r : Run} {finish : Nat}
    (simple : simpleCenterline (past ++ [r]) = true)
    (connections :
      ((past ++ [r]).zip (past ++ [r]).tail).all (fun (a,b) => joins (past ++ [r]) a b) = true →
      ((past ++ [r.withFinish finish]).zip (past ++ [r.withFinish finish]).tail).all
        (fun (a,b) => joins (past ++ [r.withFinish finish]) a b) = true)
    (newOrdered : (r.withFinish finish).wellOrdered = true)
    (newHeading : (r.withFinish finish).forward = r.forward)
    (clearStation : finish ∉ earlierStations past r)
    (clearMarks : ∀ s ∈ past ++ [r], ∀ m ∈ s.marks, m.1 ≠ finish) :
    simpleCenterline (past ++ [r.withFinish finish]) = true := by
  simp only [simpleCenterline, Bool.and_eq_true, decide_eq_true_eq] at simple ⊢
  obtain ⟨⟨⟨⟨⟨⟨nonempty, heading⟩, sorted⟩, levels⟩, stations⟩, joined⟩, marked⟩ := simple
  refine ⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · simp
  · cases past with
    | nil => simpa [newHeading] using heading
    | cons s rest => exact heading
  · simp only [List.all_append, List.all_cons, List.all_nil, Bool.and_true, newOrdered]
    exact List.all_eq_true.mpr (fun s hs => List.all_eq_true.mp sorted s (List.mem_append_left _ hs))
  · simpa only [List.map_append, List.map_cons, List.map_nil, Run.withFinish] using levels
  · rw [stationAbscissas_snoc] at stations ⊢
    refine List.nodup_append.mpr ⟨(List.nodup_append.mp stations).1, by simp, ?_⟩
    intro x hx y hy eq
    have same : x = finish := eq.trans (List.mem_singleton.mp hy)
    exact clearStation (same ▸ hx)
  · exact connections joined
  · apply List.all_eq_true.mpr
    intro s hs
    have orig : ∃ t ∈ past ++ [r], t.marks = s.marks := by
      rcases List.mem_append.mp hs with old | last
      · exact ⟨s, List.mem_append_left _ old, rfl⟩
      · obtain rfl := List.mem_singleton.mp last
        exact ⟨r, by simp, rfl⟩
    obtain ⟨t, ht, sameMarks⟩ := orig
    apply List.all_eq_true.mpr
    intro m hm
    have atT : m ∈ t.marks := sameMarks ▸ hm
    have before := List.all_eq_true.mp (List.all_eq_true.mp marked t ht) m atT
    have oldStation : m.1 ∉ stationAbscissas (past ++ [r]) := by simpa using before
    have lastStation : m.1 ≠ finish := clearMarks t ht m atT
    have clear : m.1 ∉ stationAbscissas (past ++ [r.withFinish finish]) := by
      rw [stationAbscissas_snoc] at oldStation ⊢
      rw [List.mem_append, List.mem_singleton] at oldStation ⊢
      exact not_or.mpr ⟨(not_or.mp oldStation).1, lastStation⟩
    simpa using clear

private theorem simpleCenterline_withFinish {past : List Run} {r : Run} {finish : Nat}
    (simple : simpleCenterline (past ++ [r]) = true)
    (ordered : r.wellOrdered = true)
    (highest : ∀ s ∈ past, s.height ≤ r.height)
    (outward : if r.forward then r.finish ≤ finish else finish ≤ r.finish)
    (exposed : ∀ s ∈ past, if r.forward then s.right < finish else finish < s.left) :
    simpleCenterline (past ++ [r.withFinish finish]) = true := by
  have pastOrdered (s : Run) (hs : s ∈ past) := List.all_eq_true.mp
    (by
      simp only [simpleCenterline,Bool.and_eq_true] at simple
      exact simple.1.1.1.1.2) s (List.mem_append_left _ hs)
  apply simpleCenterline_withFinish_of_clear_finish simple
    (fun h => (joins_withFinish_of_forward highest (withFinish_forward ordered outward)).trans h)
    (withFinish_ordered ordered outward)
    (withFinish_forward ordered outward) (finish_not_earlierStations ordered pastOrdered outward exposed)
  intro s sm m hm
  rcases List.mem_append.mp sm with old | last
  · have inside := s.mark_inside (pastOrdered s old) hm
    have beyond := exposed s old
    cases heading : r.forward <;> simp [heading] at beyond <;> omega
  · have inRun : m ∈ (r.withFinish finish).marks := List.mem_singleton.mp last ▸ hm
    have inside := Run.mark_inside (r.withFinish finish) (withFinish_ordered ordered outward) inRun
    change min r.start finish < m.1 ∧ m.1 < max r.start finish at inside
    omega

/-- A highest final run can be completed to a valid diagram by extending its
free end, if every other constrained segment already balances. -/
theorem check_extend_finish {past : List Run} {r : Run} {finish : Nat}
    (simple : simpleCenterline (past ++ [r]) = true)
    (matched : matchingRays (past ++ [r]) = true)
    (highest : ∀ s ∈ past, s.height ≤ r.height)
    (outward : if r.forward then r.finish ≤ finish else finish ≤ r.finish)
    (exposed : ∀ s ∈ past, if r.forward then s.right < finish else finish < s.left)
    (balanced : BalancedAwayFromFinish past r) :
    check (past ++ [r.withFinish finish]) = true := by
  have ordered : r.wellOrdered = true := by
    have all := simple
    simp only [simpleCenterline, Bool.and_eq_true] at all
    exact List.all_eq_true.mp all.1.1.1.1.2 r (by simp)
  simp [check, simpleCenterline_withFinish simple ordered highest outward exposed,
    matchingRays_withFinish finish highest, matched,
    balancedSegments_extend_finish ordered highest outward exposed balanced]

private theorem simpleCenterline_move_finish {past : List Run} {r : Run} {finish : Nat}
    (simple : simpleCenterline (past ++ [r]) = true)
    (after : ∀ x ∈ r.points, x ≠ r.finish → if r.forward then x < finish else finish < x)
    (unused : finish ∉ abscissas (past ++ [r]))
    (connections : (r.withFinish finish).forward = r.forward →
      ((past ++ [r]).zip (past ++ [r]).tail).all (fun (a,b) => joins (past ++ [r]) a b) = true →
      ((past ++ [r.withFinish finish]).zip (past ++ [r.withFinish finish]).tail).all
        (fun (a,b) => joins (past ++ [r.withFinish finish]) a b) = true) :
    r.wellOrdered = true ∧ (r.withFinish finish).wellOrdered = true ∧
      (r.withFinish finish).forward = r.forward ∧ simpleCenterline (past ++ [r.withFinish finish]) = true := by
  have ordered : r.wellOrdered = true := by
    have all := simple
    simp only [simpleCenterline,Bool.and_eq_true] at all
    exact List.all_eq_true.mp all.1.1.1.1.2 r (by simp)
  have coordinates := finishMap_order_of_clear_finish ordered after
  have newOrdered : (r.withFinish finish).wellOrdered = true := by
    rw [← withFinish_reindex ordered finish,coordinates.wellOrdered List.mem_cons_self]
    exact ordered
  have startBound := after r.start (by simp [Run.points]) (r.start_ne_finish ordered)
  have forward : (r.withFinish finish).forward = r.forward := by
    cases head : r.forward
    · simp only [head,Bool.false_eq_true,↓reduceIte] at startBound
      exact decide_eq_false startBound.not_gt
    · simp only [head,↓reduceIte] at startBound
      exact decide_eq_true startBound
  have pointUsed {p : Nat} {s : Run} (sm : s ∈ past ++ [r]) (pm : p ∈ s.points) :
      p ∈ abscissas (past ++ [r]) := List.mem_flatMap.mpr ⟨s,sm,pm⟩
  have freeStation : finish ∉ earlierStations past r := by
    intro mem
    apply unused
    cases past with
    | nil =>
      have eq : finish = r.start := by simpa [earlierStations] using mem
      exact pointUsed (by simp : r ∈ [] ++ [r]) (by simp [eq,Run.points])
    | cons s rest =>
      change finish ∈ s.start :: (s :: rest).map Run.finish at mem
      rcases List.mem_cons.mp mem with start | stop
      · exact pointUsed (by simp : s ∈ (s :: rest) ++ [r]) (by simp [start,Run.points])
      · obtain ⟨t,tm,rfl⟩ := List.mem_map.mp stop
        exact pointUsed (List.mem_append_left _ tm) (by simp [Run.points])
  have freeMarks (s : Run) (sm : s ∈ past ++ [r]) (m : Mark) (hm : m ∈ s.marks) : m.1 ≠ finish :=
    fun eq => unused (pointUsed sm (by
      rw [← eq]
      exact List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map_of_mem hm))))
  exact ⟨ordered, newOrdered, forward,
    simpleCenterline_withFinish_of_clear_finish simple (connections forward) newOrdered forward freeStation freeMarks⟩

private theorem matchingRays_withFinish_of_smaller_cover {past : List Run} {r : Run} {finish : Nat}
    (matched : matchingRays (past ++ [r]) = true)
    (cover : ∀ x, (r.withFinish finish).covers x = true → r.covers x = true) :
    matchingRays (past ++ [r.withFinish finish]) = true := by
  let short := r.withFinish finish
  have origin (s : Run) (sm : s ∈ past ++ [short]) :
      ∃ t ∈ past ++ [r], t.height = s.height ∧ t.marks = s.marks ∧
        ∀ x, s.covers x = true → t.covers x = true := by
    rcases List.mem_append.mp sm with old | last
    · exact ⟨s, List.mem_append_left _ old, rfl, rfl, fun _ h => h⟩
    · obtain rfl := List.mem_singleton.mp last
      exact ⟨r, List.mem_append_right _ (by simp), rfl, rfl, cover⟩
  apply List.all_eq_true.mpr
  intro s sm
  obtain ⟨a, am, level, marks, _⟩ := origin s sm
  apply List.all_eq_true.mpr
  intro m mm
  apply List.all_eq_true.mpr
  intro t tm
  obtain ⟨b, bm, lower, marks', covers⟩ := origin t tm
  by_cases checks : b.height < a.height ∧ t.covers m.1 = true
  · have mark := match_of_matchingRays matched am bm (marks.symm ▸ mm) checks.1 (covers _ checks.2)
    simp [← lower, ← level, checks.1, checks.2, ← marks', mark]
  · have notChecks : ¬(t.height < s.height ∧ t.covers m.1 = true) := by rwa [← lower, ← level]
    rcases not_and_or.mp notChecks with low | miss
    · simp [low]
    · simp [Bool.eq_false_iff.mpr miss]

private theorem constrained_withFinish_of_same_units {past : List Run} {r : Run} {finish : Nat}
    (top : Run) (a b : Nat)
    (same : ∀ x, a ≤ x → x < b → r.height < top.height →
      ((r.withFinish finish).left ≤ x ∧ x < (r.withFinish finish).right ↔ r.left ≤ x ∧ x < r.right)) :
    constrained (past ++ [r.withFinish finish]) top a b = constrained (past ++ [r]) top a b := by
  apply Bool.eq_iff_iff.mpr
  rw [constrained_iff, constrained_iff]
  constructor <;> intro covered x lo hi
  · obtain ⟨t, tm, low, bounds⟩ := covered x lo hi
    rcases List.mem_append.mp tm with old | last
    · exact ⟨t, List.mem_append_left _ old, low, bounds⟩
    · obtain rfl := List.mem_singleton.mp last
      exact ⟨r, List.mem_append_right _ (by simp), low, (same x lo hi low).mp bounds⟩
  · obtain ⟨t, tm, low, bounds⟩ := covered x lo hi
    rcases List.mem_append.mp tm with old | last
    · exact ⟨t, List.mem_append_left _ old, low, bounds⟩
    · have sameRun : t = r := List.mem_singleton.mp last
      subst t
      exact ⟨r.withFinish finish, List.mem_append_right _ (by simp), low, (same x lo hi low).mpr bounds⟩

private theorem visibleBalance_withFinish_of_same_cover {past : List Run} {r : Run} {finish : Nat}
    (top newTop : Run) (a b : Nat) (level : newTop.height = top.height)
    (targetCover : ∀ x, a < x → x < b → newTop.covers x = top.covers x)
    (same : ∀ x, a < x → x < b → r.height < top.height →
      (r.withFinish finish).covers x = r.covers x) :
    visibleBalance (past ++ [r.withFinish finish]) newTop a b =
      visibleBalance (past ++ [r]) top a b := by
  let short := r.withFinish finish
  have unchanged (low newLow : Run) (height : newLow.height = low.height)
      (marks : newLow.marks = low.marks) :
      balanceWhere (fun (x,_) => a < x && x < b && visible (past ++ [short]) newLow newTop x) newLow.marks =
      balanceWhere (fun (x,_) => a < x && x < b && visible (past ++ [r]) low top x) low.marks := by
    unfold balanceWhere
    rw [marks]
    apply congrArg (fun xs : List Mark => balance (xs.map Prod.snd))
    apply List.filter_congr
    rintro ⟨x,m⟩ _
    by_cases inside : a < x ∧ x < b
    · simp only [inside.1, inside.2, decide_true, Bool.true_and, visible, List.any_append,
        List.any_cons, List.any_nil, Bool.or_false, height, level, targetCover x inside.1 inside.2]
      by_cases below : r.height < top.height
      · rw [show short.height = r.height from rfl, same x inside.1 inside.2 below]
      · simp [short, Run.withFinish, below]
    · by_cases lo : a < x
      · have hi : ¬ x < b := fun hi => inside ⟨lo,hi⟩
        simp [lo,hi]
      · simp [lo]
  simp only [visibleBalance, List.map_append, List.sum_append, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, Int.add_zero]
  apply congrArg₂ (· + ·)
  · congr 1
    apply List.map_congr_left
    intro s _
    exact unchanged s s rfl rfl
  · exact unchanged r short rfl rfl

private theorem check_shrink_finish_of_clear_upper {past : List Run} {r : Run} {finish : Nat}
    (simple : simpleCenterline (past ++ [r]) = true)
    (matched : matchingRays (past ++ [r]) = true)
    (after : ∀ x ∈ r.points, x ≠ r.finish → if r.forward then x < finish else finish < x)
    (unused : finish ∉ abscissas (past ++ [r]))
    (inward : if r.forward then finish ≤ r.finish else r.finish ≤ finish)
    (clear : ∀ s ∈ past, r.height < s.height → ∀ x, s.left ≤ x → x ≤ s.right →
      if r.forward then x < finish ∨ r.finish < x else x < r.finish ∨ finish < x)
    (balanced : BalancedAwayFromFinish past r)
    (terminal : ∀ a b, (a,b) ∈ (r.withFinish finish).segments → a = finish ∨ b = finish →
      constrained (past ++ [r.withFinish finish]) (r.withFinish finish) a b = true →
      visibleBalance (past ++ [r.withFinish finish]) (r.withFinish finish) a b = 0) :
    check (past ++ [r.withFinish finish]) = true := by
  let short := r.withFinish finish
  have order := List.all_eq_true.mp
    (show (past ++ [r]).all Run.wellOrdered = true by
      simp only [simpleCenterline, Bool.and_eq_true] at simple
      exact simple.1.1.1.1.2) r (List.mem_append_right _ (by simp))
  have start := after r.start (by simp [Run.points]) (r.start_ne_finish order)
  have limits : if r.forward then
      r.left = r.start ∧ r.right = r.finish ∧ short.left = r.start ∧ short.right = finish
      else r.left = r.finish ∧ r.right = r.start ∧ short.left = finish ∧ short.right = r.start := by
    cases head : r.forward
    · have backward : r.finish ≤ r.start := Nat.le_of_not_gt (of_decide_eq_false head)
      have after : finish < r.start := by simpa only [head, Bool.false_eq_true, ↓reduceIte] using start
      simp [short, Run.withFinish, Run.left, Run.right, min_eq_right backward,
        max_eq_left backward, min_eq_right after.le, max_eq_left after.le]
    · have forward : r.start ≤ r.finish := (of_decide_eq_true head : r.start < r.finish).le
      have after : r.start < finish := by simpa only [head, ↓reduceIte] using start
      simp [short, Run.withFinish, Run.left, Run.right, min_eq_left forward,
        max_eq_right forward, min_eq_left after.le, max_eq_right after.le]
  have cover : ∀ x, short.covers x = true → r.covers x = true := by
    intro x h
    cases head : r.forward <;>
      simp only [Run.covers, Bool.and_eq_true, decide_eq_true_eq, head, Bool.false_eq_true, ↓reduceIte]
        at h limits inward ⊢ <;> omega
  obtain ⟨ordered, shortened, _, center⟩ := simpleCenterline_move_finish simple after unused
    (fun heading => joins_withFinish_of_smaller_cover heading cover)
  have coordinates := finishMap_order_of_clear_finish ordered after
  refine Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
    ⟨center,matchingRays_withFinish_of_smaller_cover matched cover⟩,?_⟩
  apply List.all_eq_true.mpr
  intro s sm
  apply List.all_eq_true.mpr
  rintro ⟨a,b⟩ seg
  change (!constrained (past ++ [short]) s a b || visibleBalance (past ++ [short]) s a b == 0) = true
  by_cases covered : constrained (past ++ [short]) s a b = true
  swap
  · simp [Bool.eq_false_iff.mpr covered]
  have zero : visibleBalance (past ++ [short]) s a b = 0 := by
    rcases List.mem_append.mp sm with old | last
    · have sorted := List.all_eq_true.mp
        (show (past ++ [r]).all Run.wellOrdered = true by
          simp only [simpleCenterline, Bool.and_eq_true] at simple
          exact simple.1.1.1.1.2) s (List.mem_append_left _ old)
      obtain ⟨left, right⟩ := Run.segment_endpoints_mem seg
      have lo := (s.point_between_edges sorted left).1
      have hi := (s.point_between_edges sorted right).2
      have stable (x : Nat) (xa : a ≤ x) (xb : x ≤ b) (above : r.height < s.height) :
          (short.left ≤ x ∧ x ≤ short.right ↔ r.left ≤ x ∧ x ≤ r.right) ∧
          (short.left ≤ x ∧ x < short.right ↔ r.left ≤ x ∧ x < r.right) := by
        have apart := clear s old above x (lo.trans xa) (xb.trans hi)
        cases head : r.forward
        · simp only [head, Bool.false_eq_true, ↓reduceIte] at apart limits inward
          rw [limits.1, limits.2.1, limits.2.2.1, limits.2.2.2]
          omega
        · simp only [head, ↓reduceIte] at apart limits inward
          rw [limits.1, limits.2.1, limits.2.2.1, limits.2.2.2]
          omega
      have same : constrained (past ++ [short]) s a b = constrained (past ++ [r]) s a b :=
        constrained_withFinish_of_same_units s a b (fun x xa xb high => (stable x xa xb.le high).2)
      have balance := visibleBalance_withFinish_of_same_cover (past := past) s s a b rfl (fun _ _ _ => rfl)
        (fun x xa xb high => by
          apply Bool.eq_iff_iff.mpr
          simp only [Run.covers, Bool.and_eq_true, decide_eq_true_eq]
          exact (stable x xa.le xb.le high).1)
      rw [balance]
      exact balanced.1 s old a b seg (same ▸ covered)
    · obtain rfl := List.mem_singleton.mp last
      by_cases moves : a = finish ∨ b = finish
      · exact terminal a b seg moves covered
      · have expanded : short.segments = r.segments.map (fun (u,v) => (finishMap r finish u, finishMap r finish v)) := by
          rw [show short = r.reindex (finishMap r finish) id from (withFinish_reindex ordered finish).symm]
          exact coordinates.segments List.mem_cons_self
        rw [expanded] at seg
        obtain ⟨⟨u,v⟩, old, same⟩ := List.mem_map.mp seg
        have uOld : u ≠ r.finish := by
          intro eq
          have atA := congrArg Prod.fst same
          exact (not_or.mp moves).1 (atA.symm.trans (by simp [finishMap, eq]))
        have vOld : v ≠ r.finish := by
          intro eq
          have atB := congrArg Prod.snd same
          exact (not_or.mp moves).2 (atB.symm.trans (by simp [finishMap, eq]))
        have bounds : (u,v) = (a,b) := by simpa [finishMap,uOld,vOld] using same
        obtain ⟨lu,rv⟩ := Prod.mk.inj bounds
        subst u
        subst v
        rw [constrained_without_highest past a b (last := short) le_rfl] at covered
        have same : constrained (past ++ [r]) r a b = constrained past short a b :=
          constrained_without_highest past a b (last := r) le_rfl
        have range (t : Run) (ord : t.wellOrdered = true) (pair : (a,b) ∈ t.segments)
            (x : Nat) (left : a < x) (right : x < b) : t.covers x = true := by
          obtain ⟨lo,hi⟩ := Run.segment_endpoints_mem pair
          have xlo := (t.point_between_edges ord lo).1.trans left.le
          have xhi := right.le.trans (t.point_between_edges ord hi).2
          simp [Run.covers,xlo,xhi]
        have preserved := visibleBalance_withFinish_of_same_cover (past := past) (finish := finish) r short a b rfl (fun x lo hi => by
          rw [range short shortened (expanded.symm ▸ List.mem_map.mpr ⟨(a,b),old,by simp [finishMap,uOld,vOld]⟩) x lo hi,
            range r ordered old x lo hi])
          (fun _ _ _ impossible => (Nat.lt_irrefl _ impossible).elim)
        rw [preserved]
        exact balanced.2 a b old uOld vOld (same.symm ▸ covered)
  simp [covered, zero]

/-- Moving the free endpoint leaves the junction word unchanged. -/
theorem word_extend_finish (past : List Run) (r : Run) (finish : Nat) :
    word (past ++ [r.withFinish finish]) = word (past ++ [r]) := by
  induction past with
  | nil => rfl
  | cons s rest ih =>
    cases rest with
    | nil => simp [word, Run.withFinish]
    | cons t rest =>
      simp [word, Run.withFinish] at ih ⊢
      exact ih

theorem BalancedAwayFromFinish.reindex {past : List Run} {r : Run} {f g : Nat → Nat}
    (balanced : BalancedAwayFromFinish past r) (order : CoordinateOrder (past ++ [r]) f g) :
    BalancedAwayFromFinish (past.map (Run.reindex f g)) (r.reindex f g) := by
  have transfer {s : Run} (hs : s ∈ past ++ [r]) {a b : Nat} (seg : (a,b) ∈ s.segments)
      (covered : constrained ((past ++ [r]).map (Run.reindex f g)) (s.reindex f g) (f a) (f b) = true)
      (orig : constrained (past ++ [r]) s a b = true → visibleBalance (past ++ [r]) s a b = 0) :
      visibleBalance ((past ++ [r]).map (Run.reindex f g)) (s.reindex f g) (f a) (f b) = 0 := by
    obtain ⟨pa, pb⟩ := Run.segment_endpoints_mem seg
    have xa : a ∈ abscissas (past ++ [r]) := List.mem_flatMap.mpr ⟨s, hs, pa⟩
    have xb : b ∈ abscissas (past ++ [r]) := List.mem_flatMap.mpr ⟨s, hs, pb⟩
    rw [order.constrained_reindex hs xa xb] at covered
    rw [order.visibleBalance_reindex hs xa xb]
    exact orig covered
  constructor
  · intro s hs a b seg covered
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hs
    have mem : t ∈ past ++ [r] := List.mem_append_left _ ht
    rw [order.segments mem] at seg
    obtain ⟨⟨c,d⟩, old, eq⟩ := List.mem_map.mp seg
    obtain ⟨ha, hb⟩ := Prod.mk.inj eq
    subst a b
    simpa only [List.map_append, List.map_cons, List.map_nil] using
      transfer mem old
        (by simpa only [List.map_append, List.map_cons, List.map_nil] using covered)
        (balanced.1 t ht c d old)
  · intro a b seg awayA awayB covered
    have mem : r ∈ past ++ [r] := by simp
    rw [order.segments mem] at seg
    obtain ⟨⟨c,d⟩, old, eq⟩ := List.mem_map.mp seg
    obtain ⟨ha, hb⟩ := Prod.mk.inj eq
    subst a b
    simpa only [List.map_append, List.map_cons, List.map_nil] using
      transfer mem old
        (by simpa only [List.map_append, List.map_cons, List.map_nil] using covered)
        (balanced.2 c d old (fun eq => awayA (congrArg f eq)) (fun eq => awayB (congrArg f eq)))

private def shiftRight : Run → Run := Run.reindex Nat.succ id

private theorem shiftRight_order (runs : List Run) : CoordinateOrder runs Nat.succ id :=
  ⟨fun _ _ => Nat.succ_lt_succ_iff, fun _ _ => Iff.rfl⟩

private def exposedFinish (past : List Run) (r : Run) : Nat :=
  if r.forward then (r.finish :: past.map Run.right).max!.succ else 0

/-- Make room on the left and extend the final run in its traversal direction. -/
def repairFinish (past : List Run) (r : Run) : List Run :=
  let shifted := past.map shiftRight
  let last := shiftRight r
  shifted ++ [last.withFinish (exposedFinish shifted last)]

theorem word_repairFinish (past : List Run) (r : Run) :
    word (repairFinish past r) = word (past ++ [r]) := by
  unfold repairFinish
  rw [word_extend_finish]
  simpa only [List.map_append, List.map_cons, List.map_nil, shiftRight] using
    (shiftRight_order (past ++ [r])).word_reindex

/-- A checked completion when the only possible imbalance is in the
terminal segment of a highest final run. -/
theorem check_repairFinish {past : List Run} {r : Run}
    (simple : simpleCenterline (past ++ [r]) = true)
    (matched : matchingRays (past ++ [r]) = true)
    (highest : ∀ s ∈ past, s.height ≤ r.height)
    (balanced : BalancedAwayFromFinish past r) :
    check (repairFinish past r) = true := by
  let shifted := past.map shiftRight
  let last := shiftRight r
  have order := shiftRight_order (past ++ [r])
  have simple' : simpleCenterline (shifted ++ [last]) = true := by
    simpa only [List.map_append, List.map_cons, List.map_nil, shifted, last, shiftRight] using
      order.simpleCenterline_reindex.trans simple
  have matched' : matchingRays (shifted ++ [last]) = true := by
    simpa only [List.map_append, List.map_cons, List.map_nil, shifted, last, shiftRight] using
      order.matchingRays_reindex.trans matched
  have highest' (s : Run) (hs : s ∈ shifted) : s.height ≤ last.height := by
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hs
    exact highest t ht
  have maxBound (x : Nat) (hx : x ∈ last.finish :: shifted.map Run.right) :
      x < (last.finish :: shifted.map Run.right).max!.succ := by
    exact Nat.lt_succ_of_le ((List.max?_eq_some_iff.mp (List.max?_eq_some_max (by simp))).2 x hx)
  refine check_extend_finish (past := shifted) (r := last) (finish := exposedFinish shifted last)
    simple' matched' highest' ?_ ?_ (balanced.reindex order)
  · cases dir : last.forward
    · simp [exposedFinish, dir]
    · simpa [exposedFinish, dir] using (maxBound last.finish List.mem_cons_self).le
  · intro s hs
    cases dir : last.forward
    · obtain ⟨t, _, rfl⟩ := List.mem_map.mp hs
      simp [exposedFinish, dir, shiftRight, Run.reindex, Run.left]
    · simpa [exposedFinish, dir] using maxBound s.right
        (List.mem_cons_of_mem _ (List.mem_map_of_mem hs))


/-- Removing a suffix of higher runs preserves the centerline and matching
conditions of the prefix. If it can affect only the last gap of the surviving roof,
extending that gap gives a checked drawing of the shorter word. -/
theorem check_repairFinish_of_higher_suffix {pre tail : List Run} {roof : Run}
    (full : check ((pre ++ [roof]) ++ tail) = true)
    (unmarked : roof.marks = [])
    (highest : ∀ s ∈ pre, s.height ≤ roof.height)
    (upper : ∀ s ∈ pre, ∀ r ∈ tail, s.height ≤ r.height) :
    check (repairFinish pre roof) = true := by
  let keep := pre ++ [roof]
  have facts := RunConditions.of_check full
  have path := (RunConnections.of_check full).prefix
  have joined : (keep.zip keep.tail).all (fun p => joins keep p.1 p.2) = true :=
    List.all_eq_true.mpr (fun p mem => path.connectors _ _ mem)
  have head : (keep.head?.map Run.forward).getD false = true := by
    have old := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp full).1).1
    simp only [simpleCenterline, Bool.and_eq_true] at old
    have heading := old.1.1.1.1.1.2
    cases pre <;> simpa [keep] using heading
  have nonempty : keep.isEmpty = false := by simp [keep]
  have ordered : keep.all Run.wellOrdered = true := by
    have := facts.ordered
    rw [List.all_append, Bool.and_eq_true] at this
    exact this.1
  have heights : (keep.map Run.height).Nodup := by
    have := facts.heights
    rw [List.map_append, List.nodup_append] at this
    exact this.1
  have simple : simpleCenterline keep = true := by
    simp [simpleCenterline, nonempty, head, ordered, heights, joined]
    exact ⟨path.stations, fun s mem a b mark => path.marks s mem (a,b) mark⟩
  have matched : matchingRays keep = true := by
    have onFull := facts.matched
    unfold matchingRays at onFull ⊢
    apply List.all_eq_true.mpr
    intro r mem
    have rChecks := List.all_eq_true.mp onFull r (List.mem_append_left _ mem)
    apply List.all_eq_true.mpr
    intro m hm
    have lowChecks := List.all_eq_true.mp rChecks m hm
    rw [List.all_append, Bool.and_eq_true] at lowChecks
    exact lowChecks.1
  refine check_repairFinish simple matched highest ⟨?_, ?_⟩
  · intro s mem a b seg covered
    have dropped (tail : List Run) (upper : ∀ r ∈ tail, s.height ≤ r.height) :
        constrained (keep ++ tail) s a b = constrained keep s a b ∧
          visibleBalance (keep ++ tail) s a b = visibleBalance keep s a b := by
      induction tail using List.reverseRecOn with
      | nil => simp
      | append_singleton tail r ih =>
        have bound := upper r (by simp)
        have earlier := ih (fun r rm => upper r (List.mem_append_left _ rm))
        rw [← List.append_assoc, constrained_without_highest _ _ _ bound,
          visibleBalance_without_highest _ _ _ bound]
        exact earlier
    have eq := dropped tail (upper s mem)
    have original := balance_of_check full (List.mem_append_left _ (List.mem_append_left _ mem))
      seg (eq.1.trans covered)
    exact eq.2.symm.trans original
  · intro a b seg awayA awayB _
    simp only [Run.segments, Run.forward, Run.points, unmarked, List.map_nil] at seg
    split at seg <;> simp_all

/-- Extending a final run retains the earlier runs up to a translation,
and contains the translated interval of the old final run. -/
theorem repairFinish_extends {pre : List Run} {roof : Run} :
    ∃ cap, repairFinish pre roof = pre.map (Run.reindex Nat.succ id) ++ [cap] ∧
      cap.height = roof.height ∧ cap.marks = roof.marks.map (fun m => (m.1 + 1, m.2)) ∧
      cap.left ≤ roof.left + 1 ∧ roof.right + 1 ≤ cap.right := by
  let shifted := pre.map shiftRight
  let old := shiftRight roof
  let cap := old.withFinish (exposedFinish shifted old)
  refine ⟨cap,rfl,rfl,rfl, ?_⟩
  have oldValues : old.start = roof.start + 1 ∧ old.finish = roof.finish + 1 := ⟨rfl,rfl⟩
  have cover : min old.start (exposedFinish shifted old) ≤ min old.start old.finish ∧
      max old.start old.finish ≤ max old.start (exposedFinish shifted old) := by
    cases dir : old.forward
    · have orientation : ¬ old.start < old.finish := of_decide_eq_false dir
      simp only [exposedFinish, dir, Bool.false_eq_true, ite_false]
      omega
    · have orientation : old.start < old.finish := of_decide_eq_true dir
      have bound : old.finish < (old.finish :: shifted.map Run.right).max!.succ :=
        Nat.lt_succ_of_le ((List.max?_eq_some_iff.mp (List.max?_eq_some_max (by simp))).2 _
          List.mem_cons_self)
      simp only [exposedFinish, dir, ite_true]
      omega
  change min old.start (exposedFinish shifted old) ≤ min roof.start roof.finish + 1 ∧
    max roof.start roof.finish + 1 ≤ max old.start (exposedFinish shifted old)
  rw [oldValues.1, oldValues.2] at cover
  omega

private theorem adjacent_in_zip (pre post : List Run) (a b : Run) :
    (a,b) ∈ (pre ++ a :: b :: post).zip (pre ++ a :: b :: post).tail := by
  induction pre with
  | nil => simp
  | cons p pre ih =>
    cases pre with
    | nil => simp
    | cons q tail =>
      simp only [List.cons_append, List.tail_cons, List.zip_cons_cons, List.mem_cons] at ih ⊢
      exact Or.inr ih

/-- A run cannot extend past the start of its predecessor when it
lies between the heights at the preceding turn. -/
theorem span_within_of_three_joined_runs {runs : List Run} {a b c : Run}
    (first : joins runs a b = true) (second : joins runs b c = true) (member : c ∈ runs)
    (below : min a.height b.height < c.height) (above : c.height < max a.height b.height) :
    b.left ≤ c.left ∧ c.right ≤ b.right := by
  simp only [joins, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at first second
  have clear := List.all_eq_true.mp first.2 c member
  rw [first.1.1] at clear
  have misses : c.covers b.start = false := by simpa [below,above] using clear
  have connected : b.finish = c.start := second.1.1
  have different : b.forward ≠ c.forward := second.1.2
  cases dir : b.forward <;> cases next : c.forward <;> rw [dir,next] at different <;> try contradiction
  · have leftwards : ¬ b.start < b.finish := of_decide_eq_false dir
    have rightwards : c.start < c.finish := of_decide_eq_true next
    simp only [Run.covers, Run.left, Run.right, min_eq_left rightwards.le, max_eq_right rightwards.le,
      min_eq_right (Nat.le_of_not_gt leftwards), max_eq_left (Nat.le_of_not_gt leftwards),
      Bool.and_eq_false_iff, decide_eq_false_iff_not] at misses ⊢
    omega
  · have rightwards : b.start < b.finish := of_decide_eq_true dir
    have leftwards : ¬ c.start < c.finish := of_decide_eq_false next
    simp only [Run.covers, Run.left, Run.right, min_eq_right (Nat.le_of_not_gt leftwards),
      max_eq_left (Nat.le_of_not_gt leftwards), min_eq_left rightwards.le, max_eq_right rightwards.le,
      Bool.and_eq_false_iff, decide_eq_false_iff_not] at misses ⊢
    omega

theorem final_run_span_within_of_between_heights {pre : List Run} {roof tip : Run}
    (checked : check (pre ++ [roof, tip]) = true) (nonempty : pre ≠ [])
    (upper : ∀ s ∈ pre, s.height < tip.height) (low : tip.height < roof.height) :
    roof.left ≤ tip.left ∧ tip.right ≤ roof.right := by
  let port := pre.getLast nonempty
  have before : (port, roof) ∈ (pre ++ [roof,tip]).zip (pre ++ [roof,tip]).tail := by
    have split : pre ++ [roof,tip] = pre.dropLast ++ [port,roof,tip] := calc
      _ = (pre.dropLast ++ [port]) ++ [roof,tip] :=
        congrArg (· ++ [roof,tip]) (List.dropLast_append_getLast nonempty).symm
      _ = _ := by simp
    rw [split]
    exact adjacent_in_zip pre.dropLast [tip] port roof
  have after : (roof, tip) ∈ (pre ++ [roof,tip]).zip (pre ++ [roof,tip]).tail :=
    adjacent_in_zip pre [] roof tip
  exact span_within_of_three_joined_runs (joins_of_check checked before) (joins_of_check checked after)
    (by simp) ((min_le_left _ _).trans_lt (upper _ (List.getLast_mem nonempty)))
    (low.trans_le (le_max_right _ _))

/-- Two final runs whose heights lie between the preceding roof and
the retained prefix have horizontal spans contained in that roof. -/
theorem final_pair_spans_within {pre : List Run} {roof trough tip : Run}
    (checked : check (pre ++ [roof,trough,tip]) = true) (nonempty : pre ≠ [])
    (upper : ∀ s ∈ pre, s.height < trough.height)
    (middle : trough.height < tip.height) (low : tip.height < roof.height) :
    (roof.left ≤ trough.left ∧ trough.right ≤ roof.right) ∧
      (roof.left ≤ tip.left ∧ tip.right ≤ roof.right) := by
  let port := pre.getLast nonempty
  have split : pre = pre.dropLast ++ [port] := (List.dropLast_append_getLast nonempty).symm
  have before : (port, roof) ∈ (pre ++ [roof,trough,tip]).zip (pre ++ [roof,trough,tip]).tail := by
    have eq : pre ++ [roof,trough,tip] = pre.dropLast ++ [port,roof,trough,tip] := calc
      _ = (pre.dropLast ++ [port]) ++ [roof,trough,tip] := congrArg (· ++ [roof,trough,tip]) split
      _ = _ := by simp
    rw [eq]
    exact adjacent_in_zip pre.dropLast [trough,tip] port roof
  have center : (roof, trough) ∈ (pre ++ [roof,trough,tip]).zip (pre ++ [roof,trough,tip]).tail :=
    adjacent_in_zip pre [tip] roof trough
  have after : (trough, tip) ∈ (pre ++ [roof,trough,tip]).zip (pre ++ [roof,trough,tip]).tail := by
    simpa only [List.append_assoc, List.singleton_append] using adjacent_in_zip (pre ++ [roof]) [] trough tip
  have first := span_within_of_three_joined_runs (joins_of_check checked before) (joins_of_check checked center)
    (List.mem_append_right _ (by simp)) ((min_le_left _ _).trans_lt (upper port (List.getLast_mem nonempty)))
    ((middle.trans low).trans_le (le_max_right _ _))
  have second := span_within_of_three_joined_runs (joins_of_check checked center) (joins_of_check checked after)
    (List.mem_append_right _ (by simp)) ((min_le_right _ _).trans_lt middle) (low.trans_le (le_max_left _ _))
  exact ⟨first, first.1.trans second.1, second.2.trans first.2⟩

/-- The highest run of a checked drawing can be extended to a final
endpoint strictly beyond all previous runs. -/
theorem exists_extreme_finish_of_highest {past : List Run} {r : Run}
    (checked : check (past ++ [r]) = true)
    (highest : ∀ s ∈ past, s.height < r.height) :
    ∃ before last, check (before ++ [last]) = true ∧
      word (before ++ [last]) = word (past ++ [r]) ∧
      (∀ s ∈ before, s.height < last.height) ∧
      ∀ s ∈ before, if last.forward then s.right < last.finish else last.finish < s.left := by
  have balanced : BalancedAwayFromFinish past r := by
    constructor
    · intro s mem a b gap covered
      exact balance_of_check checked (List.mem_append_left _ mem) gap covered
    · intro a b gap _ _
      exact balance_of_check checked (by simp) gap
  have facts := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp checked).1
  let before := past.map shiftRight
  let shifted := shiftRight r
  let last := shifted.withFinish (exposedFinish before shifted)
  have maxBound (x : Nat) (mem : x ∈ shifted.finish :: before.map Run.right) :
      x < (shifted.finish :: before.map Run.right).max!.succ :=
    Nat.lt_succ_of_le ((List.max?_eq_some_iff.mp (List.max?_eq_some_max (by simp))).2 x mem)
  have outward : if shifted.forward then shifted.finish ≤ last.finish else last.finish ≤ shifted.finish := by
    cases dir : shifted.forward
    · simp [last, exposedFinish, Run.withFinish, dir]
    · simpa [last, exposedFinish, Run.withFinish, dir] using
        (maxBound shifted.finish List.mem_cons_self).le
  have ordered : shifted.wellOrdered = true := by
    have valid := (shiftRight_order _).check_reindex.trans checked
    exact List.all_eq_true.mp (ordered_of_check valid) _ (List.mem_map_of_mem (by simp))
  have dir : last.forward = shifted.forward := withFinish_forward ordered outward
  refine ⟨before,last,check_repairFinish facts.1 facts.2 (fun s mem => (highest s mem).le) balanced,
    word_repairFinish past r, ?_, ?_⟩
  · intro s mem
    obtain ⟨t,tm,rfl⟩ := List.mem_map.mp mem
    exact highest t tm
  · intro s mem
    rw [dir]
    cases heading : shifted.forward
    · obtain ⟨t,_,rfl⟩ := List.mem_map.mp mem
      simp [last, exposedFinish, Run.withFinish, heading, shiftRight, Run.reindex, Run.left]
    · simpa [last, exposedFinish, Run.withFinish, heading] using
        maxBound s.right (List.mem_cons_of_mem _ (List.mem_map_of_mem mem))

private theorem simpleCenterline_snoc_unmarked {past : List Run} {last added : Run}
    (simple : simpleCenterline (past ++ [last]) = true)
    (unmarked : added.marks = []) (ordered : added.wellOrdered = true)
    (newHeight : added.height ∉ (past ++ [last]).map Run.height)
    (newStation : added.finish ∉ stationAbscissas (past ++ [last]))
    (marksMiss : ∀ s ∈ past ++ [last], ∀ m ∈ s.marks, m.1 ≠ added.finish)
    (oldClear : ∀ s ∈ past, added.covers s.finish = false)
    (joinedLast : joins ((past ++ [last]) ++ [added]) last added = true) :
    simpleCenterline ((past ++ [last]) ++ [added]) = true := by
  let runs := past ++ [last]
  have stations : stationAbscissas (runs ++ [added]) = stationAbscissas runs ++ [added.finish] := by
    cases past <;> simp [runs, stationAbscissas, List.append_assoc]
  change simpleCenterline runs = true at simple
  simp only [simpleCenterline, Bool.and_eq_true, decide_eq_true_eq] at simple ⊢
  obtain ⟨⟨⟨⟨⟨⟨_, heading⟩, sorted⟩, levels⟩, distinct⟩, joined⟩, marked⟩ := simple
  refine ⟨⟨⟨⟨⟨⟨by simp, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · cases past <;> exact heading
  · change (runs ++ [added]).all Run.wellOrdered = true
    simpa only [List.all_append, List.all_cons, List.all_nil, ordered, Bool.and_true] using sorted
  · change ((runs ++ [added]).map Run.height).Nodup
    rw [List.map_append, List.map_cons, List.map_nil]
    exact List.nodup_append.mpr
      ⟨levels, List.nodup_singleton added.height, fun h hh k hk eq =>
        newHeight ((eq.trans (List.mem_singleton.mp hk)) ▸ hh)⟩
  · rw [stations]
    exact List.nodup_append.mpr
      ⟨distinct, List.nodup_singleton added.finish, fun x hx y hy eq =>
        newStation ((eq.trans (List.mem_singleton.mp hy)) ▸ hx)⟩
  · rw [zip_tail_snoc]
    apply List.all_eq_true.mpr
    rintro ⟨a, b⟩ pair
    rcases List.mem_append.mp pair with old | new
    · have earlier : a ∈ past := by
        have fromPast := old
        change (a, b) ∈ (past ++ [last]).zip (past ++ [last]).tail at fromPast
        rw [zip_tail_snoc] at fromPast
        rcases List.mem_append.mp fromPast with internal | terminal
        · exact (List.of_mem_zip internal).1
        · obtain ⟨s, hs, equal⟩ := List.mem_map.mp terminal
          have eq : s = a := congrArg Prod.fst equal
          rw [← eq]
          exact List.mem_of_getLast? (Option.mem_toList.mp hs)
      have original := List.all_eq_true.mp joined (a, b) old
      change joins (runs ++ [added]) a b = true
      simpa only [joins, List.all_append, List.all_cons, List.all_nil,
        oldClear a earlier, Bool.and_false, Bool.not_false, Bool.and_true] using original
    · have eq : (a, b) = (last, added) := by simpa [runs] using new
      cases eq
      exact joinedLast
  · apply List.all_eq_true.mpr
    intro s mem
    rcases List.mem_append.mp mem with old | new
    · apply List.all_eq_true.mpr
      intro m hm
      have clear := List.all_eq_true.mp (List.all_eq_true.mp marked s old) m hm
      have oldStation : m.1 ∉ stationAbscissas runs := by simpa using clear
      change (!(stationAbscissas (runs ++ [added])).contains m.1) = true
      rw [stations]
      simp [oldStation, marksMiss s old m hm]
    · rw [List.mem_singleton.mp new, unmarked]
      rfl

private theorem matchingRays_snoc_unmarked {runs : List Run} {added : Run}
    (matched : matchingRays runs = true) (unmarked : added.marks = [])
    (misses : ∀ s ∈ runs, ∀ m ∈ s.marks, added.covers m.1 = false) :
    matchingRays (runs ++ [added]) = true := by
  apply List.all_eq_true.mpr
  intro s mem
  rcases List.mem_append.mp mem with old | new
  · apply List.all_eq_true.mpr
    intro m hm
    have checked := List.all_eq_true.mp (List.all_eq_true.mp matched s old) m hm
    simpa [misses s old m hm] using checked
  · rw [List.mem_singleton.mp new, unmarked]
    rfl

private theorem visibleBalance_snoc_unmarked {runs : List Run} {added : Run}
    (unmarked : added.marks = [])
    (misses : ∀ s ∈ runs, ∀ m ∈ s.marks, added.covers m.1 = false)
    (r : Run) (a b : Nat) :
    visibleBalance (runs ++ [added]) r a b = visibleBalance runs r a b := by
  unfold visibleBalance
  simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    unmarked, balanceWhere, List.filter_nil, balance, Int.add_zero]
  congr 1
  apply List.map_congr_left
  intro s hs
  congr 1
  apply congrArg (List.map Prod.snd)
  apply List.filter_congr
  intro m hm
  simp [visible, List.any_append, misses s hs m hm]

private theorem balancedSegments_snoc_unmarked {runs : List Run} {added : Run}
    (valid : check runs = true) (unmarked : added.marks = [])
    (misses : ∀ s ∈ runs, ∀ m ∈ s.marks, added.covers m.1 = false)
    (grid : ∀ s ∈ runs, ∀ q ∈ s.points, q % 3 = 0)
    (short : ∀ q, added.left ≤ q → q < added.right → q % 3 ≠ 1) :
    balancedSegments (runs ++ [added]) = true := by
  apply List.all_eq_true.mpr
  intro r hr
  apply List.all_eq_true.mpr
  rintro ⟨a, b⟩ hs
  by_cases constrainedNew : constrained (runs ++ [added]) r a b = true
  · suffices visibleBalance (runs ++ [added]) r a b = 0 by simp [this]
    rcases List.mem_append.mp hr with old | new
    · have ga := grid r old a (r.segment_endpoints_mem hs).1
      have gb := grid r old b (r.segment_endpoints_mem hs).2
      have constrainedOld : constrained runs r a b = true := by
        apply (constrained_iff runs r a b).mpr
        intro x hx xb
        let probe := 3 * (x / 3) + 1
        have inside : a ≤ probe ∧ probe < b := by dsimp [probe]; omega
        obtain ⟨s, mem, lower, left, right⟩ := (constrained_iff (runs ++ [added]) r a b).mp
          constrainedNew probe inside.1 inside.2
        have oldS : s ∈ runs := by
          rcases List.mem_append.mp mem with kept | same
          · exact kept
          · obtain rfl := List.mem_singleton.mp same
            exact (short probe left right (by dsimp [probe]; omega)).elim
        have gl := grid s oldS s.left (by
          rw [Run.left, Nat.min_def]
          split <;> simp [Run.points])
        have gr := grid s oldS s.right (by
          rw [Run.right, Nat.max_def]
          split <;> simp [Run.points])
        exact ⟨s, oldS, lower, by dsimp [probe] at left right; omega,
          by dsimp [probe] at left right; omega⟩
      rw [visibleBalance_snoc_unmarked unmarked misses]
      exact balance_of_check valid old hs constrainedOld
    · have eq : r = added := List.mem_singleton.mp new
      subst r
      rw [visibleBalance_snoc_unmarked unmarked misses]
      unfold visibleBalance
      rw [List.map_congr_left (g := fun _ => (0 : Int)) (fun s mem => by
        unfold balanceWhere
        have empty : s.marks.filter (fun (x, _) => a < x && x < b && visible runs s added x) = [] := by
          apply List.filter_eq_nil_iff.mpr
          rintro ⟨x, ray⟩ atMark
          simp [visible, misses s mem (x, ray) atMark]
        simp [empty, balance])]
      simp
  · simp [show constrained (runs ++ [added]) r a b = false by simpa using constrainedNew]

private def terminalRun (last : Run) (level : Nat) : Run :=
  ⟨last.finish, if last.forward then last.finish - 1 else last.finish + 1, level, []⟩

private theorem check_snoc_terminalRun {past : List Run} {last : Run} (level : Nat)
    (valid : check (past ++ [last]) = true)
    (grid : ∀ s ∈ past ++ [last], ∀ q ∈ s.points, q % 3 = 0)
    (fresh : ∀ s ∈ past ++ [last], s.height ≠ level)
    (clear : ∀ s ∈ past ++ [last],
      min last.height level < s.height → s.height < max last.height level →
      s.covers last.finish = false) :
    check ((past ++ [last]) ++ [terminalRun last level]) = true := by
  let runs := past ++ [last]
  let added := terminalRun last level
  have lastMem : last ∈ runs := by simp [runs]
  have finishGrid := grid last lastMem last.finish (by simp [Run.points])
  have shape : added.finish = (if last.forward then last.finish - 1 else last.finish + 1) := rfl
  have span : (added.left, added.right) =
      if last.forward then (last.finish - 1, last.finish) else (last.finish, last.finish + 1) := by
    change (min last.finish added.finish, max last.finish added.finish) = _
    rw [shape]
    cases last.forward <;> simp
  have positive : last.forward = true → 0 < last.finish := by
    simp only [Run.forward, decide_eq_true_eq]
    omega
  have nextHeading : added.forward = !last.forward := by
    change decide (last.finish < added.finish) = !last.forward
    cases heading : last.forward
    · simp [shape, heading]
    · simp [shape, heading]
  have ordered : added.wellOrdered = true := by
    change (([added.start, added.finish] : List Nat).zip [added.finish]).all
      (fun (a, b) => if added.forward then a < b else b < a) = true
    cases heading : last.forward
    · simp [nextHeading, heading, show added.start = last.finish from rfl, shape]
    · have nonzero := positive heading
      simp only [nextHeading, heading, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        show added.start = last.finish from rfl, shape, List.zip_cons_cons, List.zip_nil_right,
        List.all_cons, List.all_nil, Bool.and_true, decide_eq_true_eq]
      omega
  have short (q : Nat) (ql : added.left ≤ q) (qr : q < added.right) : q % 3 ≠ 1 := by
    have left := congrArg Prod.fst span
    have right := congrArg Prod.snd span
    cases heading : last.forward <;> simp only [heading, Bool.false_eq_true, ↓reduceIte] at left right <;> omega
  have away {q : Nat} (multiple : q % 3 = 0) (notFinish : q ≠ last.finish) : added.covers q = false := by
    apply Bool.eq_false_iff.mpr
    intro covered
    obtain ⟨ql, qr⟩ : added.left ≤ q ∧ q ≤ added.right := by simpa [Run.covers] using covered
    have left := congrArg Prod.fst span
    have right := congrArg Prod.snd span
    cases heading : last.forward <;> simp only [heading, Bool.false_eq_true, ↓reduceIte] at left right <;> omega
  have offGrid : added.finish % 3 ≠ 0 := by
    cases heading : last.forward
    · simp only [shape, heading, Bool.false_eq_true, ↓reduceIte]
      omega
    · have nonzero := positive heading
      simp only [shape, heading, ↓reduceIte]
      omega
  have checks := valid
  simp only [check, Bool.and_eq_true] at checks
  obtain ⟨⟨simple, matched⟩, _⟩ := checks
  have stationGrid {x : Nat} (hx : x ∈ stationAbscissas runs) : x % 3 = 0 := by
    rcases List.mem_append.mp hx with atStart | atEnd
    · cases past with
      | nil =>
        have eq : x = last.start := by simpa [runs] using atStart
        rw [eq]
        exact grid last lastMem _ (by simp [Run.points])
      | cons t rest =>
        have eq : x = t.start := by simpa [runs] using atStart
        rw [eq]
        exact grid t (by simp) _ (by simp [Run.points])
    · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp atEnd
      exact grid s hs s.finish (by simp [Run.points])
  have nodup : (stationAbscissas runs).Nodup := by
    simp only [simpleCenterline, Bool.and_eq_true, decide_eq_true_eq] at simple
    exact simple.1.1.2
  have finishes : (past.map Run.finish ++ [last.finish]).Nodup := by
    unfold stationAbscissas at nodup
    simpa only [runs, List.map_append, List.map_cons, List.map_nil] using (List.nodup_append.mp nodup).2.1
  have oldClear (s : Run) (hs : s ∈ past) : added.covers s.finish = false := by
    apply away (grid s (List.mem_append_left _ hs) s.finish (by simp [Run.points]))
    exact fun eq => (List.nodup_append.mp finishes).2.2 _ (List.mem_map_of_mem hs) _ (by simp) eq
  have misses (s : Run) (hs : s ∈ runs) (m : Mark) (hm : m ∈ s.marks) : added.covers m.1 = false := by
    apply away (grid s hs m.1 (by simp [Run.points, List.mem_map_of_mem hm]))
    have allClear : runs.all (fun t => t.marks.all (fun k => !(stationAbscissas runs).contains k.1)) = true := by
      simp only [simpleCenterline, Bool.and_eq_true] at simple
      exact simple.2
    have clear := List.all_eq_true.mp (List.all_eq_true.mp allClear s hs) m hm
    have outside : m.1 ∉ stationAbscissas runs := by simpa using clear
    exact fun eq => outside (eq ▸ (by simp [stationAbscissas, runs] : last.finish ∈ stationAbscissas runs))
  have marksMiss (s : Run) (hs : s ∈ runs) (m : Mark) (hm : m ∈ s.marks) : m.1 ≠ added.finish :=
    fun eq => offGrid (eq ▸ grid s hs m.1 (by simp [Run.points, List.mem_map_of_mem hm]))
  have newHeight : added.height ∉ runs.map Run.height := by
    intro mem
    obtain ⟨s, hs, eq⟩ := List.mem_map.mp mem
    exact fresh s hs eq
  have joinedLast : joins (runs ++ [added]) last added = true := by
    have turns : (last.forward != added.forward) = true := by
      rw [nextHeading]
      cases last.forward <;> rfl
    simp only [joins, show added.start = last.finish from rfl, beq_self_eq_true, turns, Bool.true_and]
    apply List.all_eq_true.mpr
    intro s mem
    change !(decide (min last.height level < s.height ∧ s.height < max last.height level)
      && s.covers last.finish) = true
    by_cases between : min last.height level < s.height ∧ s.height < max last.height level
    · rcases List.mem_append.mp mem with old | new
      · simp [clear s old between.1 between.2]
      · obtain rfl := List.mem_singleton.mp new
        change min last.height level < level ∧ level < max last.height level at between
        omega
    · simp only [between, decide_false, Bool.false_and, Bool.false_eq_true, Bool.not_false]
  have center := simpleCenterline_snoc_unmarked simple rfl ordered newHeight
    (fun mem => offGrid (stationGrid mem)) marksMiss oldClear joinedLast
  exact Bool.and_eq_true_iff.mpr
    ⟨Bool.and_eq_true_iff.mpr ⟨center, matchingRays_snoc_unmarked matched rfl misses⟩,
      balancedSegments_snoc_unmarked valid rfl misses grid short⟩

/-- Balanced boundary gaps and internal gaps also balance the segments
obtained by adjoining horizontal endpoints. -/
theorem gapBalance_with_endpoints {top bottom : List Mark} {lo hi : Nat}
    (bounds : ∀ m ∈ bottom, lo < m.1 ∧ m.1 < hi)
    (ends : BoundaryBalances 0 0 top bottom)
    (between : ∀ p ∈ top.zip top.tail, gapBalance p.1.1 p.2.1 bottom = 0) :
    let xs := (lo :: top.map Prod.fst) ++ [hi]
    ∀ p ∈ xs.zip xs.tail, gapBalance p.1 p.2 bottom = 0 := by
  intro xs p mem
  dsimp only [xs] at mem
  rw [zip_tail_snoc] at mem
  rcases top with _ | ⟨first, rest⟩
  · have eq : p = (lo, hi) := by simpa using mem
    subst p
    unfold gapBalance balanceWhere
    rw [List.filter_eq_self.mpr (fun m hm => by simp [(bounds m hm).1, (bounds m hm).2])]
    simpa [BoundaryBalances] using ends
  · change p ∈ (lo, first.1) :: ((first.1 :: rest.map Prod.fst).zip (rest.map Prod.fst)) ++
      (lo :: first.1 :: rest.map Prod.fst).getLast?.toList.map (fun q => (q, hi)) at mem
    rcases List.mem_append.mp mem with beginOrInside | final
    · rcases List.mem_cons.mp beginOrInside with rfl | internal
      · have lead := ends.1
        unfold leading gapBalance balanceWhere at *
        have same : bottom.filter (fun m => lo < m.1 && m.1 < first.1) =
            bottom.filter (fun m => m.1 < first.1) :=
          List.filter_congr (fun m hm => by simp [(bounds m hm).1])
        rwa [same]
      · have zipMap :
            (first.1 :: rest.map Prod.fst).zip (rest.map Prod.fst) =
              ((first :: rest).zip rest).map (Prod.map Prod.fst Prod.fst) := by
          change ((first :: rest).map Prod.fst).zip (rest.map Prod.fst) = _
          rw [List.zip_map]
        rw [zipMap] at internal
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp internal
        exact between q hq
    · let t := (first :: rest).getLast (by simp)
      have getLast? : (lo :: first.1 :: rest.map Prod.fst).getLast? = some t.1 := by
        rw [List.getLast?_cons_cons]
        change ((first :: rest).map Prod.fst).getLast? = _
        rw [List.getLast?_map, List.getLast?_eq_some_getLast (by simp)]
        rfl
      rw [getLast?] at final
      have eq : p = (t.1, hi) := by simpa using final
      subst p
      have trail := ends.2
      unfold trailing gapBalance balanceWhere at *
      rw [List.getLast?_eq_some_getLast (by simp)] at trail
      have same : bottom.filter (fun m => t.1 < m.1 && m.1 < hi) =
          bottom.filter (fun m => t.1 < m.1) :=
        List.filter_congr (fun m hm => by simp [(bounds m hm).2])
      rwa [same]

/-- A new highest run inside the previous highest span sees only that
run. Matching its marks there also matches every lower run. -/
theorem checksAgainst_of_matching_highest {past : List Run} {last added : Run}
    (valid : check (past ++ [last]) = true)
    (highest : ∀ s ∈ past, s.height < last.height) (higher : last.height < added.height)
    (inside : last.left ≤ added.left ∧ added.right ≤ last.right)
    (ordered : added.wellOrdered = true) (matched : ∀ m ∈ added.marks, m ∈ last.marks)
    (gaps : ∀ a b, (a, b) ∈ added.segments → gapBalance a b last.marks = 0) :
    ChecksAgainst added (past ++ [last]) := by
  refine ⟨ordered, ?_, ?_⟩
  · intro m hm s hs cover
    rcases List.mem_append.mp hs with before | terminal
    · exact match_of_matchingRays (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp valid).1).2
        (by simp) (List.mem_append_left _ before) (matched m hm) (highest s before) cover
    · obtain rfl := List.mem_singleton.mp terminal
      exact matched m hm
  · intro a b gap _
    have left := (added.point_between_edges ordered (Run.segment_endpoints_mem gap).1).1
    have right := (added.point_between_edges ordered (Run.segment_endpoints_mem gap).2).2
    have cover (q : Run) (lo : q.left ≤ a) (hi : b ≤ q.right)
        {x : Nat} (ax : a < x) (xb : x < b) : q.covers x = true := by
      simp [Run.covers, lo.trans ax.le, xb.le.trans hi]
    have oldInvisible (s : Run) (mem : s ∈ past) :
        balanceWhere (fun m => a < m.1 && m.1 < b && visible (past ++ [last]) s added m.1) s.marks = 0 := by
      unfold balanceWhere
      have empty : s.marks.filter
          (fun m => a < m.1 && m.1 < b && visible (past ++ [last]) s added m.1) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro m _
        by_cases ax : a < m.1
        · by_cases xb : m.1 < b
          · have hidden := cover last (inside.1.trans left) (right.trans inside.2) ax xb
            simp [ax, xb, visible, List.any_append, highest s mem, higher, hidden]
          · simp [xb]
        · simp [ax]
      simp [empty, balance]
    have visibleLast : balanceWhere
        (fun m => a < m.1 && m.1 < b && visible (past ++ [last]) last added m.1) last.marks =
        gapBalance a b last.marks := by
      unfold gapBalance balanceWhere
      congr 2
      apply List.filter_congr
      intro m _
      have clear : past.any
          (fun between => last.height < between.height && between.height < added.height && between.covers m.1) =
          false := by
        rw [List.any_eq_false]
        intro s hs
        simp [(highest s hs).not_gt]
      by_cases ax : a < m.1 <;> by_cases xb : m.1 < b <;>
        simp [ax, xb, visible, higher, List.any_append, clear, cover added left right]
    unfold visibleBalance
    rw [List.map_append, List.sum_append, List.map_congr_left (g := fun _ => (0 : Int))
      oldInvisible, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, visibleLast, gaps a b gap]
    simp

/-- Append a run above the old drawing when the new connector clears
all intervening runs and the new endpoint avoids old stations and marks. -/
theorem check_snoc_above_all_of_clear_join {past : List Run} {last added : Run}
    (valid : check (past ++ [last]) = true)
    (top : ∀ s ∈ past ++ [last], s.height < added.height)
    (clearJoin : ∀ s ∈ past ++ [last], last.height < s.height → s.covers last.finish = false)
    (start : added.start = last.finish) (direction : added.forward = !last.forward)
    (station : added.finish ∉ stationAbscissas (past ++ [last]))
    (clear : ∀ s ∈ past ++ [last], ∀ m ∈ s.marks, m.1 ≠ added.finish)
    (retainedMarks : ∀ m ∈ added.marks, ∃ s ∈ past ++ [last], m ∈ s.marks)
    (checks : ChecksAgainst added (past ++ [last])) :
    check ((past ++ [last]) ++ [added]) = true := by
  let old := past ++ [last]
  have conditions := (RunConditions.iff_checks_against_lower old).mp (RunConditions.of_check valid)
  have newConditions : RunConditions (old ++ [added]) := by
    apply (RunConditions.iff_checks_against_lower _).mpr
    refine ⟨?_, ?_⟩
    · rw [List.map_append, List.map_singleton, List.nodup_append]
      refine ⟨conditions.1, by simp, ?_⟩
      intro a ha b hb
      obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ha
      obtain rfl := List.mem_singleton.mp hb
      exact (top s hs).ne
    · intro r hr
      rcases List.mem_append.mp hr with kept | new
      · have eq : belowHeight (old ++ [added]) r.height = belowHeight old r.height := by
          simp [belowHeight, (top r kept).not_gt]
        rw [eq]
        exact conditions.2 r kept
      · obtain rfl := List.mem_singleton.mp new
        have kept : belowHeight (old ++ [r]) r.height = old := by
          simp only [belowHeight, List.filter_append, lt_irrefl, decide_false, List.filter_cons,
            Bool.false_eq_true, ↓reduceIte, List.filter_nil, List.append_nil]
          exact List.filter_eq_self.mpr (fun s hs => decide_eq_true (top s hs))
        exact kept.symm ▸ checks
  have oldPath := RunConnections.of_check valid
  have stations : stationAbscissas (old ++ [added]) = stationAbscissas old ++ [added.finish] := by
    cases past <;> simp [old, stationAbscissas, List.append_assoc]
  have newPath : RunConnections (old ++ [added]) := by
    refine ⟨?_, ?_, ?_⟩
    · rw [stations, List.nodup_append]
      refine ⟨oldPath.stations, by simp, ?_⟩
      intro a inOld b inNew
      obtain rfl := List.mem_singleton.mp inNew
      exact fun eq => station (eq ▸ inOld)
    · intro a b mem
      rw [zip_tail_snoc] at mem
      rcases List.mem_append.mp mem with edge | edge
      · have members := List.of_mem_zip edge
        have bMem : b ∈ old := List.mem_of_mem_tail members.2
        rw [joins_without_highest old a b added (max_le (top a members.1).le (top b bMem).le)]
        exact oldPath.connectors a b edge
      · have eq : (a, b) = (last, added) := by simpa [old] using edge
        cases eq
        simp only [joins, start, beq_self_eq_true, direction, Bool.true_and, Bool.and_eq_true]
        constructor
        · cases last.forward <;> rfl
        · apply List.all_eq_true.mpr
          intro s mem
          rcases List.mem_append.mp mem with oldS | newS
          · have higher := top last (by simp)
            by_cases between : last.height < s.height
            · simp [clearJoin s oldS between]
            · simp [min_eq_left higher.le, between]
          · obtain rfl := List.mem_singleton.mp newS
            have higher := top last (by simp)
            simp [max_eq_right higher.le]
    · intro r hr m hm
      rw [stations, List.mem_append, List.mem_singleton]
      rcases List.mem_append.mp hr with retained | fresh
      · exact not_or.mpr ⟨oldPath.marks r retained m hm, clear r retained m hm⟩
      · obtain rfl := List.mem_singleton.mp fresh
        obtain ⟨s, hs, atHost⟩ := retainedMarks m hm
        exact not_or.mpr ⟨oldPath.marks s hs m atHost, clear s hs m atHost⟩
  apply newPath.check newConditions
  have simple := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp valid).1).1
  simp only [simpleCenterline, Bool.and_eq_true] at simple
  have starts := simple.1.1.1.1.1.2
  cases past <;> simpa [old] using starts

/-- Append a highest run if its checks against the old drawing are
satisfied and its new endpoint avoids the old stations and markers. -/
theorem check_snoc_highest {past : List Run} {last added : Run}
    (valid : check (past ++ [last]) = true)
    (highest : ∀ s ∈ past, s.height < last.height) (higher : last.height < added.height)
    (start : added.start = last.finish) (direction : added.forward = !last.forward)
    (station : added.finish ∉ stationAbscissas (past ++ [last]))
    (clear : ∀ s ∈ past ++ [last], ∀ m ∈ s.marks, m.1 ≠ added.finish)
    (subset : added.marks.Sublist last.marks.reverse)
    (checks : ChecksAgainst added (past ++ [last])) :
    check ((past ++ [last]) ++ [added]) = true := by
  have below (s : Run) (mem : s ∈ past ++ [last]) : s.height ≤ last.height := by
    rcases List.mem_append.mp mem with old | endpoint
    · exact (highest s old).le
    · obtain rfl := List.mem_singleton.mp endpoint
      exact le_rfl
  exact check_snoc_above_all_of_clear_join valid
    (fun s mem => (below s mem).trans_lt higher)
    (fun s mem above => ((below s mem).not_gt above).elim)
    start direction station clear
    (fun m hm => ⟨last, by simp, List.mem_reverse.mp (subset.subset hm)⟩) checks

/-- The final run contributes its incoming turn and its ray labels. -/
theorem word_snoc_run (past : List Run) (last added : Run) :
    word ((past ++ [last]) ++ [added]) =
      word (past ++ [last]) ++ [if added.height < last.height then .east else .west] ++
        added.marks.map (fun m => if m.2 = Ray.north then Junction.north else .south) := by
  induction past with
  | nil => simp [word, List.append_assoc]
  | cons r past ih =>
    cases past <;> simp only [List.cons_append, List.nil_append, word, List.append_assoc] at ih ⊢ <;>
      simp [← ih]

/-- An unmarked final run contributes only its incoming turn to the word. -/
theorem word_snoc_unmarked (past : List Run) (last added : Run) (unmarked : added.marks = []) :
    word ((past ++ [last]) ++ [added]) =
      word (past ++ [last]) ++ [if added.height < last.height then .east else .west] := by
  induction past with
  | nil => simp [word, unmarked]
  | cons r past ih =>
    cases past <;> simp only [List.cons_append, List.nil_append, word, List.append_assoc] at ih ⊢ <;>
      simp [unmarked, ← ih]

private def terminalScale : Run → Run :=
  Run.reindex (fun q => 3 * q) (fun h => 2 * h + 1)

/-- Place a backwards run above a sorted ray list. The run stops just
before the suffix matched by its rays, leaving earlier marks outside. -/
theorem exists_reversed_run_matching_suffix {lo hi height : Nat} {floor : List Mark} {rays suffix : List Ray}
    (width : lo + 1 < hi) (startGrid : lo % 3 = 0) (endGrid : hi % 3 = 0)
    (sorted : floor.Pairwise (fun m p => m.1 < p.1))
    (bounds : ∀ m ∈ floor, lo < m.1 ∧ m.1 < hi ∧ m.1 % 3 = 0)
    (part : suffix <:+ floor.map Prod.snd) (fit : Arrangable 0 0 rays suffix) :
    ∃ (stop : Nat) (marks : List Mark),
      let added : Run := ⟨hi, stop, height, marks⟩
      lo < stop ∧ stop < hi ∧ stop % 3 ≠ 0 ∧ added.wellOrdered = true ∧
      marks.Sublist floor.reverse ∧ marks.map Prod.snd = rays.reverse ∧
      ∀ a b, (a,b) ∈ added.segments → gapBalance a b floor = 0 := by
  obtain ⟨skipped, parts⟩ := part
  obtain ⟨discarded, kept, splits, _, keptRead⟩ := List.map_eq_append_iff.mp (parts.symm)
  have pieces := List.pairwise_append.mp (splits ▸ sorted)
  obtain ⟨marks, marksRead, keptSub, ends, between⟩ := fit.positioned kept keptRead pieces.2.1
  have sub : marks.Sublist floor := splits.symm ▸ List.sublist_append_of_sublist_right keptSub
  let cut := (discarded.getLast?.map Prod.fst).getD lo
  have insidePrevious (m : Mark) (mem : m ∈ floor) : lo < m.1 ∧ m.1 < hi :=
    ⟨(bounds m mem).1, (bounds m mem).2.1⟩
  have gridMark (m : Mark) (mem : m ∈ floor) : m.1 % 3 = 0 := (bounds m mem).2.2
  have margins : lo ≤ cut ∧ cut + 1 < hi ∧ cut % 3 = 0 ∧
      (∀ m ∈ discarded, m.1 ≤ cut) ∧ ∀ m ∈ kept, cut + 1 < m.1 := by
    cases endCut : discarded.getLast? with
    | none =>
      have empty : discarded = [] := List.getLast?_eq_none_iff.mp endCut
      have atStart : cut = lo := by simp [cut, endCut]
      rw [atStart]
      refine ⟨le_rfl, width, startGrid, by simp [empty], ?_⟩
      intro m hm
      have old : m ∈ floor := splits.symm ▸ List.mem_append_right _ hm
      have lt := (insidePrevious m old).1
      have grid := gridMark m old
      omega
    | some p =>
      have atMark : cut = p.1 := by simp [cut, endCut]
      have pd : p ∈ discarded := List.mem_of_getLast? endCut
      have old : p ∈ floor := splits.symm ▸ List.mem_append_left _ pd
      have limits := insidePrevious p old
      have grid := gridMark p old
      have widthCut : cut + 1 < hi := by omega
      refine ⟨by omega, widthCut, by simpa only [atMark] using grid, ?_, ?_⟩
      · intro m hm
        have nonempty : discarded ≠ [] := fun eq => by simp [eq] at endCut
        have lastEq : discarded.getLast nonempty = p := by
          rwa [List.getLast?_eq_some_getLast nonempty, Option.some.injEq] at endCut
        have decomposition : discarded = discarded.dropLast ++ [p] := by
          rw [← lastEq, List.dropLast_append_getLast]
        have distinct := decomposition ▸ pieces.1
        have prior := decomposition ▸ hm
        rcases List.mem_append.mp prior with earlier | atLast
        · exact atMark.symm ▸ ((List.pairwise_append.mp distinct).2.2 m earlier p (by simp)).le
        · simpa only [List.mem_singleton.mp atLast, atMark] using (le_rfl : p.1 ≤ p.1)
      · intro m hm
        have lt := pieces.2.2 p pd m hm
        have inOld : m ∈ floor := splits.symm ▸ List.mem_append_right _ hm
        have onGrid := gridMark m inOld
        omega
  let added : Run := ⟨hi, cut + 1, height, marks.reverse⟩
  have reverseDir : added.forward = false := decide_eq_false (Nat.not_lt_of_ge margins.2.1.le)
  have left : added.left = cut + 1 := Nat.min_eq_right margins.2.1.le
  have right : added.right = hi := Nat.max_eq_left margins.2.1.le
  have allBounds (m : Mark) (mem : m ∈ kept) : added.left < m.1 ∧ m.1 < added.right := by
    rw [left, right]
    exact ⟨margins.2.2.2.2 m mem, (insidePrevious m (splits.symm ▸ List.mem_append_right _ mem)).2⟩
  have ascendingPoints : added.pointsLeftToRight.Pairwise (· < ·) := by
    rw [Run.pointsLeftToRight_eq, Run.marksLeftToRight, reverseDir]
    change (added.left :: (marks.reverse.reverse.map Prod.fst ++ [added.right])).Pairwise (· < ·)
    rw [List.reverse_reverse, List.pairwise_cons, List.pairwise_append]
    refine ⟨?_, List.pairwise_map.mpr (pieces.2.1.sublist keptSub), by simp, ?_⟩
    · intro x hx
      rcases List.mem_append.mp hx with marker | endpoint
      · obtain ⟨m, hm, rfl⟩ := List.mem_map.mp marker
        exact (allBounds m (keptSub.subset hm)).1
      · obtain rfl := List.mem_singleton.mp endpoint
        simpa only [left, right] using margins.2.1
    · intro x hx y hy
      obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hx
      obtain rfl := List.mem_singleton.mp hy
      exact (allBounds m (keptSub.subset hm)).2
  have addedOrdered : added.wellOrdered = true := by
    have decreasing : added.points.Pairwise (fun a b => b < a) :=
      List.pairwise_reverse.mp (by simpa [Run.pointsLeftToRight, reverseDir] using ascendingPoints)
    exact List.all_eq_true.mpr (fun p hp => by simp [reverseDir, rel_of_adjacent decreasing hp])
  have gaps (a b : Nat) (gap : (a, b) ∈ added.segments) : gapBalance a b floor = 0 := by
    have limit := (added.point_between_edges addedOrdered (Run.segment_endpoints_mem gap).1).1
    have omitted : discarded.filter (fun m => a < m.1 && m.1 < b) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro m hm
      have bound := margins.2.2.2.1 m hm
      rw [left] at limit
      simp [show ¬ a < m.1 by omega]
    have same : gapBalance a b floor = gapBalance a b kept := by
      rw [gapBalance, gapBalance, balanceWhere, balanceWhere, splits, List.filter_append, omitted, List.nil_append]
    rw [same]
    change (a, b) ∈ added.pointsLeftToRight.zip added.pointsLeftToRight.tail at gap
    rw [Run.pointsLeftToRight_eq] at gap
    exact gapBalance_with_endpoints allBounds ends between (a, b)
      (by simpa [Run.marksLeftToRight, reverseDir, added] using gap)
  refine ⟨cut + 1, marks.reverse, by have := margins.1; omega, margins.2.1, ?_,
    addedOrdered, sub.reverse, ?_, gaps⟩
  · have := margins.2.2.1
    omega
  · simpa only [List.map_reverse] using congrArg List.reverse marksRead

/-- A balanced match into a suffix of the highest run gives a new
highest run, preserving a leftmost start. Its finish stops before the
unmatched prefix of the lower run. -/
theorem exists_check_append_matched_suffix_west_of_highest_forward {past : List Run} {last : Run}
    (valid : check (past ++ [last]) = true)
    (highest : ∀ s ∈ past, s.height < last.height)
    (forward : last.forward = true)
    (extreme : ∃ head tail, past ++ [last] = head :: tail ∧ ∀ s ∈ tail, head.start < s.left)
    {rays suffix : List Ray} (part : suffix <:+ last.marks.map Prod.snd)
    (fit : Arrangable 0 0 rays suffix) :
    ∃ head tail, check (head :: tail) = true ∧
      word (head :: tail) = word (past ++ [last]) ++ [.west] ++
        rays.reverse.map (fun r => if r = .north then Junction.north else .south) ∧
      ∀ s ∈ tail, head.start < s.left := by
  let before := past.map terminalScale
  let previous := terminalScale last
  let old := before ++ [previous]
  have reindex : old = (past ++ [last]).map terminalScale := by simp [old, before, previous]
  have scaleOrder : CoordinateOrder (past ++ [last]) (fun q => 3 * q) (fun h => 2 * h + 1) :=
    ⟨fun {_ _} _ _ => by omega, fun {_ _} _ _ => by omega⟩
  have checked : check old = true := reindex ▸ (scaleOrder.check_reindex.trans valid)
  have read : word old = word (past ++ [last]) := reindex ▸ scaleOrder.word_reindex
  have asc : previous.forward = true := by
    have width := of_decide_eq_true forward
    exact decide_eq_true (by change 3 * last.start < 3 * last.finish; omega)
  have width : previous.start + 1 < previous.finish := by
    have beforeFinish := of_decide_eq_true forward
    change 3 * last.start + 1 < 3 * last.finish
    omega
  have high (s : Run) (mem : s ∈ before) : s.height < previous.height := by
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp mem
    change 2 * r.height + 1 < 2 * last.height + 1
    have := highest r hr
    omega
  have ordered := List.all_eq_true.mp (RunConditions.of_check checked).ordered previous (by simp [old])
  have sorted : previous.marks.Pairwise (fun a b => a.1 < b.1) := by
    simpa only [Run.marksLeftToRight, asc, ↓reduceIte] using previous.marks_increasing ordered
  have labels : previous.marks.map Prod.snd = last.marks.map Prod.snd := by
    change (last.marks.map (fun m : Mark => (3 * m.1, m.2))).map Prod.snd = last.marks.map Prod.snd
    rw [List.map_map]
    exact List.map_congr_left (fun _ _ => rfl)
  have startGrid : previous.start % 3 = 0 := by
    change (3 * last.start) % 3 = 0
    omega
  have endGrid : previous.finish % 3 = 0 := by
    change (3 * last.finish) % 3 = 0
    omega
  have prevLeft : previous.left = previous.start := Nat.min_eq_left (of_decide_eq_true asc).le
  have prevRight : previous.right = previous.finish := Nat.max_eq_right (of_decide_eq_true asc).le
  have bounds (m : Mark) (mem : m ∈ previous.marks) :
      previous.start < m.1 ∧ m.1 < previous.finish ∧ m.1 % 3 = 0 := by
    have located := previous.mark_inside ordered mem
    rw [prevLeft, prevRight] at located
    refine ⟨located.1, located.2, ?_⟩
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp mem
    change (3 * k.1) % 3 = 0
    omega
  obtain ⟨stop, marks, lo, hi, offGrid, addedOrdered, sub, marksRead, gaps⟩ :=
    exists_reversed_run_matching_suffix (height := previous.height + 1)
      width startGrid endGrid sorted bounds (labels.symm ▸ part) fit
  let added : Run := ⟨previous.finish, stop, previous.height + 1, marks⟩
  have reverseDir : added.forward = false := decide_eq_false hi.not_gt
  have left : added.left = stop := Nat.min_eq_right hi.le
  have right : added.right = previous.finish := Nat.max_eq_left hi.le
  have matched := checksAgainst_of_matching_highest checked high (Nat.lt_succ_self previous.height)
    ⟨by rw [left, prevLeft]; exact lo.le, by rw [right, prevRight]⟩ addedOrdered
    (fun m hm => List.mem_reverse.mp (sub.subset hm)) gaps
  have grid (s : Run) (mem : s ∈ old) : s.start % 3 = 0 ∧ s.finish % 3 = 0 ∧
      ∀ m ∈ s.marks, m.1 % 3 = 0 := by
    obtain ⟨r, _, rfl⟩ := List.mem_map.mp (reindex ▸ mem)
    refine ⟨by simp [terminalScale, Run.reindex], by simp [terminalScale, Run.reindex], ?_⟩
    intro m hm
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hm
    change (3 * k.1) % 3 = 0
    omega
  have finishOffGrid : added.finish % 3 ≠ 0 := offGrid
  have fresh : added.finish ∉ stationAbscissas old := by
    intro mem
    apply finishOffGrid
    rcases List.mem_append.mp mem with start | terminal
    · obtain ⟨r, hr, atStart⟩ := Option.mem_toList.mp start |> Option.mem_map.mp
      exact atStart ▸ (grid r (List.mem_of_mem_head? hr)).1
    · obtain ⟨r, hr, atEnd⟩ := List.mem_map.mp terminal
      exact atEnd ▸ (grid r hr).2.1
  have good := check_snoc_highest checked high (Nat.lt_succ_self previous.height)
    rfl (by simp [reverseDir, asc]) fresh
    (fun s hs m hm eq => finishOffGrid (eq ▸ (grid s hs).2.2 m hm)) sub matched
  obtain ⟨first, rest, shape, startExtreme⟩ := extreme
  have path : old ++ [added] = terminalScale first :: (rest.map terminalScale ++ [added]) := by
    rw [reindex, shape, List.map_cons, List.cons_append]
  refine ⟨terminalScale first, rest.map terminalScale ++ [added], path ▸ good, ?_, ?_⟩
  · rw [← path, show old = before ++ [previous] from rfl, word_snoc_run]
    rw [show word (before ++ [previous]) = word (past ++ [last]) from read]
    have spelled := congrArg (List.map (fun r => if r = Ray.north then Junction.north else Junction.south))
      marksRead
    simpa only [added, Nat.lt_succ_self, Nat.not_succ_lt_self, ↓reduceIte, List.map_map,
      Function.comp_def, List.append_assoc, List.cons_append, List.nil_append] using
      congrArg (fun labels => word (past ++ [last]) ++ Junction.west :: labels) spelled
  · intro s mem
    rcases List.mem_append.mp mem with original | new
    · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp original
      have apart := startExtreme r hr
      change 3 * first.start < min (3 * r.start) (3 * r.finish)
      change first.start < min r.start r.finish at apart
      omega
    · obtain rfl := List.mem_singleton.mp new
      rw [left]
      have lm : last ∈ first :: rest := shape ▸ (by simp : last ∈ past ++ [last])
      have startLe : first.start ≤ last.start := by
        rcases List.mem_cons.mp lm with rfl | later
        · exact le_rfl
        · exact (startExtreme last later).le.trans (Nat.min_le_left _ _)
      change 3 * last.start < stop at lo
      change 3 * first.start < stop
      omega

/-- A balanced match against the final highest run can be drawn above
it with opposite traversal direction, preserving a leftmost start. -/
theorem exists_check_append_matched_west_of_highest_forward {past : List Run} {last : Run}
    (valid : check (past ++ [last]) = true)
    (highest : ∀ s ∈ past, s.height < last.height)
    (forward : last.forward = true)
    (extreme : ∃ head tail, past ++ [last] = head :: tail ∧ ∀ s ∈ tail, head.start < s.left)
    {rays : List Ray} (fit : Arrangable 0 0 rays (last.marks.map Prod.snd)) :
    ∃ head tail, check (head :: tail) = true ∧
      word (head :: tail) = word (past ++ [last]) ++ [.west] ++
        rays.reverse.map (fun r => if r = .north then Junction.north else .south) ∧
      ∀ s ∈ tail, head.start < s.left :=
  exists_check_append_matched_suffix_west_of_highest_forward valid highest forward extreme
    ⟨[], rfl⟩ fit

private theorem check_append_terminalRun {past : List Run} {r : Run}
    (valid : check (past ++ [r]) = true) (level : Nat)
    (fresh : ∀ s ∈ past ++ [r], 2 * s.height + 1 ≠ level)
    (clear : ∀ s ∈ past ++ [r],
      min (2 * r.height + 1) level < 2 * s.height + 1 →
      2 * s.height + 1 < max (2 * r.height + 1) level →
      s.covers r.finish = false) :
    let old := past.map terminalScale ++ [terminalScale r]
    let added := terminalRun (terminalScale r) level
    check (old ++ [added]) = true ∧
      word (old ++ [added]) = word (past ++ [r]) ++
        [if level < 2 * r.height + 1 then .east else .west] := by
  let scale := terminalScale
  let old := past.map scale
  let last := scale r
  have order : CoordinateOrder (past ++ [r]) (fun q => 3 * q) (fun h => 2 * h + 1) :=
    ⟨fun {_ _} _ _ => by omega, fun {_ _} _ _ => by omega⟩
  have mapped : (past ++ [r]).map scale = old ++ [last] := by simp [old, last]
  have checked : check (old ++ [last]) = true := by
    rw [← mapped]
    exact order.check_reindex.trans valid
  have grid (s : Run) (mem : s ∈ old ++ [last]) (q : Nat) (point : q ∈ s.points) : q % 3 = 0 := by
    rw [← mapped] at mem
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp mem
    rcases List.mem_cons.mp point with atStart | later
    · rw [atStart]
      change (3 * t.start) % 3 = 0
      omega
    · rcases List.mem_append.mp later with atMark | atEnd
      · obtain ⟨m, hm, rfl⟩ := List.mem_map.mp atMark
        obtain ⟨marker, _, rfl⟩ := List.mem_map.mp hm
        change (3 * marker.1) % 3 = 0
        omega
      · obtain rfl := List.mem_singleton.mp atEnd
        change (3 * t.finish) % 3 = 0
        omega
  have avoids (s : Run) (mem : s ∈ old ++ [last])
      (lo : min last.height level < s.height) (hi : s.height < max last.height level) :
      s.covers last.finish = false := by
    rw [← mapped] at mem
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp mem
    have safe := clear t ht lo hi
    apply Bool.eq_false_iff.mpr
    intro cover
    have box : min (3 * t.start) (3 * t.finish) ≤ 3 * r.finish ∧
        3 * r.finish ≤ max (3 * t.start) (3 * t.finish) := by
      simpa only [scale, last, terminalScale, Run.reindex, Run.covers, Run.left, Run.right,
        Bool.and_eq_true, decide_eq_true_eq] using cover
    have oldBox : t.left ≤ r.finish ∧ r.finish ≤ t.right := by
      change min t.start t.finish ≤ r.finish ∧ r.finish ≤ max t.start t.finish
      omega
    exact Bool.false_ne_true (safe.symm.trans (by
      simpa only [Run.covers, Bool.and_eq_true, decide_eq_true_eq] using oldBox))
  refine ⟨check_snoc_terminalRun level checked grid ?_ avoids, ?_⟩
  · intro s mem
    rw [← mapped] at mem
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp mem
    exact fresh t ht
  · change word ((old ++ [last]) ++ [terminalRun last level]) = _
    have reads : word ((past ++ [r]).map scale) = word (past ++ [r]) := order.word_reindex
    rw [word_snoc_unmarked old last _ rfl, ← mapped, reads]
    rfl

private def terminalTurnLevel (r : Run) (east : Bool) : Nat :=
  if east then 2 * r.height else 2 * r.height + 2

private theorem check_append_scaled_turn {past : List Run} {r : Run}
    (valid : check (past ++ [r]) = true) (east : Bool) :
    let before := past.map terminalScale ++ [terminalScale r]
    let last := terminalRun (terminalScale r) (terminalTurnLevel r east)
    check (before ++ [last]) = true ∧
      word (before ++ [last]) = word (past ++ [r]) ++ [if east then .east else .west] := by
  let level := terminalTurnLevel r east
  have fresh (s : Run) (_ : s ∈ past ++ [r]) : 2 * s.height + 1 ≠ level := by
    dsimp [level,terminalTurnLevel]
    split <;> omega
  have clear (s : Run) (_ : s ∈ past ++ [r])
      (lo : min (2 * r.height + 1) level < 2 * s.height + 1)
      (hi : 2 * s.height + 1 < max (2 * r.height + 1) level) : s.covers r.finish = false := by
    cases east <;> simp only [level, terminalTurnLevel, Bool.false_eq_true, ite_false, ite_true] at lo hi <;> omega
  obtain ⟨checked, read⟩ := check_append_terminalRun valid level fresh clear
  have label : (if level < 2 * r.height + 1 then Junction.east else .west) =
      (if east then .east else .west) := by
    cases east <;> simp only [level, terminalTurnLevel, Bool.false_eq_true, ite_false, ite_true] <;> split <;> first | rfl | omega
  exact ⟨checked,read.trans (congrArg _ (congrArg List.singleton label))⟩

/-- Add one short west turn after spacing the coordinates. The entire
old drawing is retained with its lengths and heights scaled uniformly. -/
theorem check_append_short_west {past : List Run} {r : Run}
    (valid : check (past ++ [r]) = true) :
    let scaled := (past ++ [r]).map (Run.reindex (fun q => 3 * q) (fun h => 2 * h + 1))
    let tip := if r.forward then 3 * r.finish - 1 else 3 * r.finish + 1
    let cap : Run := ⟨3 * r.finish, tip, 2 * r.height + 2, []⟩
    check (scaled ++ [cap]) = true ∧ word (scaled ++ [cap]) = word (past ++ [r]) ++ [.west] := by
  have heading : (terminalScale r).forward = r.forward := by
    simp [terminalScale, Run.reindex, Run.forward]
  have result := check_append_scaled_turn valid false
  simp only [terminalRun, terminalTurnLevel, heading, Bool.false_eq_true, ite_false] at result
  simpa only [List.map_append, List.map_singleton, terminalScale, Run.reindex] using result

private theorem check_append_turn {past : List Run} {r : Run}
    (valid : check (past ++ [r]) = true) (east : Bool) :
    ∃ before last, word (before ++ [last]) = word (past ++ [r]) ++ [if east then .east else .west] ∧
      check (before ++ [last]) = true ∧
      (east = false → (∀ s ∈ past, s.height < r.height) → ∀ s ∈ before, s.height < last.height) := by
  let before := past.map terminalScale ++ [terminalScale r]
  let level := terminalTurnLevel r east
  obtain ⟨checked,read⟩ := check_append_scaled_turn valid east
  refine ⟨before, terminalRun (terminalScale r) level, read, checked, ?_⟩
  rintro rfl highest s mem
  rcases List.mem_append.mp mem with earlier | oldLast
  · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp earlier
    have lt := highest u hu
    change 2 * u.height + 1 < 2 * r.height + 2
    omega
  · obtain rfl := List.mem_singleton.mp oldLast
    exact Nat.lt_succ_self _

private theorem check_append_highest_terminalRun {past : List Run} {r : Run}
    (valid : check (past ++ [r]) = true)
    (clear : ∀ s ∈ past, r.height < s.height → s.covers r.finish = false) :
    let before := past.map terminalScale ++ [terminalScale r]
    let level := 2 * ((past ++ [r]).map Run.height).toFinset.sup id + 2
    let last := terminalRun (terminalScale r) level
    check (before ++ [last]) = true ∧
      word (before ++ [last]) = word (past ++ [r]) ++ [.west] ∧
      ∀ s ∈ before, s.height < last.height := by
  let maxHeight := ((past ++ [r]).map Run.height).toFinset.sup id
  let level := 2 * maxHeight + 2
  have below (s : Run) (mem : s ∈ past ++ [r]) : 2 * s.height + 1 < level := by
    have bound : s.height ≤ maxHeight :=
      Finset.le_sup (f := id) (List.mem_toFinset.mpr (List.mem_map_of_mem mem))
    dsimp [level]
    omega
  have oldBelow := below r (by simp)
  have avoids (s : Run) (mem : s ∈ past ++ [r])
      (lo : min (2 * r.height + 1) level < 2 * s.height + 1)
      (_ : 2 * s.height + 1 < max (2 * r.height + 1) level) : s.covers r.finish = false := by
    rw [min_eq_left oldBelow.le] at lo
    have higher : r.height < s.height := by omega
    exact (List.mem_append.mp mem).elim
      (fun earlier => clear s earlier higher)
      (fun own => ((List.mem_singleton.mp own ▸ higher).false).elim)
  obtain ⟨checked, read⟩ := check_append_terminalRun valid level (fun s hs => (below s hs).ne) avoids
  refine ⟨checked, ?_, ?_⟩
  · rwa [ite_eq_right oldBelow.not_gt] at read
  · intro s mem
    have mapped : s ∈ (past ++ [r]).map terminalScale := by simpa only [List.map_append, List.map_cons, List.map_nil]
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp mapped
    exact below t ht

/-- If no higher run crosses the final endpoint, a west turn there
can start a new highest run. -/
theorem check_append_west_of_clear_finish {past : List Run} {r : Run}
    (valid : check (past ++ [r]) = true)
    (clear : ∀ s ∈ past, r.height < s.height → s.covers r.finish = false) :
    ∃ before last, check (before ++ [last]) = true ∧
      word (before ++ [last]) = word (past ++ [r]) ++ [.west] ∧
      ∀ s ∈ before, s.height < last.height := by
  exact ⟨_, _, check_append_highest_terminalRun valid clear⟩

/-- A final endpoint beyond all earlier spans can start a new west
run that spans the whole drawing, with no markers on that run. -/
theorem check_append_spanning_west_preserving_prefix {past : List Run} {r : Run}
    (valid : check (past ++ [r]) = true)
    (extreme : ∀ s ∈ past, if r.forward then s.right < r.finish else r.finish < s.left) :
    ∃ before last, check (before ++ [last]) = true ∧
      word (before ++ [last]) = word (past ++ [r]) ++ [.west] ∧ last.marks = [] ∧
      before = (past ++ [r]).map (Run.reindex (fun x => 3 * x + 1) (fun h => 2 * h + 1)) ∧
      ∀ s ∈ before, s.height < last.height ∧ last.left ≤ s.left ∧ s.right ≤ last.right := by
  have clear (s : Run) (sm : s ∈ past) (_ : r.height < s.height) : s.covers r.finish = false := by
    have bound := extreme s sm
    cases dir : r.forward <;> simp [dir] at bound <;>
      simp [Run.covers, bound.not_ge]
  let before := past.map terminalScale ++ [terminalScale r]
  let level := 2 * ((past ++ [r]).map Run.height).toFinset.sup id + 2
  let tip := terminalRun (terminalScale r) level
  have core : check (before ++ [tip]) = true ∧
      word (before ++ [tip]) = word (past ++ [r]) ++ [.west] ∧
      ∀ s ∈ before, s.height < tip.height := check_append_highest_terminalRun valid clear
  obtain ⟨checked, reads, highest⟩ := core
  have balanced : BalancedAwayFromFinish before tip := by
    constructor
    · intro s sm a b gap covered
      exact balance_of_check checked (List.mem_append_left _ sm) gap covered
    · intro a b gap _ _
      exact balance_of_check checked (List.mem_append_right _ (List.mem_singleton_self tip)) gap
  have repaired := check_repairFinish
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp checked).1).1
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp checked).1).2
    (fun s sm => (highest s sm).le) balanced
  let front := before.map shiftRight
  let cap := shiftRight tip
  let last := cap.withFinish (exposedFinish front cap)
  have mapped : front = (past ++ [r]).map (Run.reindex (fun x => 3 * x + 1) (fun h => 2 * h + 1)) := by
    simp only [front, before, List.map_append, List.map_cons, List.map_nil, List.map_map]
    congr 1 <;> simp [shiftRight, terminalScale, Function.comp_def, Run.reindex, List.map_map, Nat.succ_eq_add_one] <;>
      intros <;> rfl
  refine ⟨front,last,repaired,(word_repairFinish before tip).trans reads,rfl,mapped,fun s sm => ?_⟩
  obtain ⟨q, qm, rfl⟩ := List.mem_map.mp sm
  refine ⟨highest q qm, ?_⟩
  have qOld : q ∈ (past ++ [r]).map terminalScale := by simpa only [before, List.map_append, List.map_cons, List.map_nil] using qm
  obtain ⟨t,tm,rfl⟩ := List.mem_map.mp qOld
  have forward : (terminalScale r).forward = r.forward := by simp [terminalScale, Run.reindex, Run.forward]
  cases dir : r.forward
  · have leftBound : r.finish ≤ t.left := by
      rcases List.mem_append.mp tm with within | self
      · exact (by simpa [dir] using extreme t within : r.finish < t.left).le
      · obtain rfl := List.mem_singleton.mp self
        unfold Run.left
        exact le_min (Nat.le_of_not_gt (of_decide_eq_false dir)) le_rfl
    have heading : cap.forward = true := by
      change decide (3 * r.finish + 1 < (if (terminalScale r).forward then 3 * r.finish - 1 else 3 * r.finish + 1) + 1) = true
      rw [forward, dir]
      simp
    have maxLe : (shiftRight (terminalScale t)).right ≤ (cap.finish :: front.map Run.right).max! :=
      (List.max?_eq_some_iff.mp (List.max?_eq_some_max (by simp))).2 _
        (List.mem_cons_of_mem _ (List.mem_map_of_mem sm))
    have finish : last.finish = (cap.finish :: front.map Run.right).max!.succ := by
      simp [last, exposedFinish, heading, Run.withFinish]
    have startLe : last.start ≤ (shiftRight (terminalScale t)).left := by
      change 3 * r.finish + 1 ≤ min (3 * t.start + 1) (3 * t.finish + 1)
      change r.finish ≤ min t.start t.finish at leftBound
      omega
    exact ⟨(min_le_left _ _).trans startLe, maxLe.trans ((Nat.le_succ _).trans_eq finish.symm |>.trans (le_max_right _ _))⟩
  · have rightBound : t.right ≤ r.finish := by
      rcases List.mem_append.mp tm with within | self
      · exact (by simpa [dir] using extreme t within : t.right < r.finish).le
      · obtain rfl := List.mem_singleton.mp self
        unfold Run.right
        exact max_le (of_decide_eq_true dir).le le_rfl
    have positive : 0 < 3 * r.finish := by
      have start : r.start < r.finish := of_decide_eq_true dir
      omega
    have heading : cap.forward = false := by
      change decide (3 * r.finish + 1 < (if (terminalScale r).forward then 3 * r.finish - 1 else 3 * r.finish + 1) + 1) = false
      rw [forward, dir]
      simp only [ite_true]
      exact decide_eq_false (by omega)
    have finish : last.finish = 0 := by simp [last, exposedFinish, heading, Run.withFinish]
    have startGe : (shiftRight (terminalScale t)).right ≤ last.start := by
      change max (3 * t.start + 1) (3 * t.finish + 1) ≤ 3 * r.finish + 1
      change max t.start t.finish ≤ r.finish at rightBound
      omega
    exact ⟨(min_le_right _ _).trans (by rw [finish]; omega), startGe.trans (le_max_left _ _)⟩

/-- A final endpoint beyond all earlier spans can start a new west
run that spans the whole drawing, with no markers on that run. -/
theorem check_append_spanning_west_of_extreme_finish {past : List Run} {r : Run}
    (valid : check (past ++ [r]) = true)
    (extreme : ∀ s ∈ past, if r.forward then s.right < r.finish else r.finish < s.left) :
    ∃ before last, check (before ++ [last]) = true ∧
      word (before ++ [last]) = word (past ++ [r]) ++ [.west] ∧ last.marks = [] ∧
      ∀ s ∈ before, s.height < last.height ∧ last.left ≤ s.left ∧ s.right ≤ last.right := by
  obtain ⟨before, last, valid, read, marks, _, span⟩ :=
    check_append_spanning_west_preserving_prefix valid extreme
  exact ⟨before, last, valid, read, marks, span⟩

/-- A word ending in west has a checked drawing with highest final
run exactly when its prefix has a checked drawing with clear space
above the final endpoint. -/
theorem exists_check_highest_finish_west_iff (w : List Junction) :
    (∃ (pre : List Run) (last : Run), check (pre ++ [last]) = true ∧
      word (pre ++ [last]) = w ++ [.west] ∧ (∀ s ∈ pre, s.height < last.height)) ↔
    (∃ (pre : List Run) (last : Run), check (pre ++ [last]) = true ∧
      word (pre ++ [last]) = w ∧
      (∀ s ∈ pre, last.height < s.height → s.covers last.finish = false)) := by
  constructor
  · rintro ⟨pre,last,checked,read,highest⟩
    have nonempty : pre ≠ [] := by
      intro nil
      subst pre
      have impossible : Junction.west ∈ word [last] := read.symm ▸ (by simp)
      obtain ⟨m,_,label⟩ := List.mem_map.mp (by simpa only [word, List.append_nil] using impossible)
      split at label <;> contradiction
    obtain ⟨before,r,rfl⟩ : ∃ before r, pre = before ++ [r] :=
      ⟨pre.dropLast,pre.getLast nonempty,(List.dropLast_append_getLast nonempty).symm⟩
    have lastMark : last.marks = [] := by
      by_contra someMark
      have endpoint := congrArg List.getLast? read
      rw [word_snoc_run, List.getLast?_append_of_ne_nil _ (by simpa using someMark),
        List.getLast?_map, List.getLast?_eq_some_getLast someMark] at endpoint
      simp only [List.getLast?_append, List.getLast?_cons, List.getLast?_nil,
        Option.some_or, Option.map_some, Option.some.injEq] at endpoint
      split at endpoint <;> contradiction
    have above := highest r (by simp)
    have prefixChecked : check (before ++ [r]) = true := by
      apply check_prefix_of_no_lower_overlap checked (by simp)
      intro s hs t ht below
      obtain rfl := List.mem_singleton.mp ht
      exact ((highest s hs).not_gt below).elim
    have prefixRead : word (before ++ [r]) = w := by
      rw [word_snoc_unmarked before r last lastMark,ite_eq_right above.not_gt] at read
      exact List.append_cancel_right read
    have bound : (r,last) ∈ ((before ++ [r]) ++ [last]).zip ((before ++ [r]) ++ [last]).tail := by
      rw [zip_tail_snoc]
      apply List.mem_append_right
      apply List.mem_map.mpr
      refine ⟨r,?_,rfl⟩
      simp
    have joinsPair := (RunConnections.of_check checked).connectors r last bound
    refine ⟨before,r,prefixChecked,prefixRead,?_⟩
    intro s hs higher
    have pair := (Bool.and_eq_true_iff.mp joinsPair).2
    have actual := List.all_eq_true.mp pair s (by simp [hs])
    have between : min r.height last.height < s.height ∧ s.height < max r.height last.height := by
      simpa only [min_eq_left above.le,max_eq_right above.le] using
        And.intro higher (highest s (List.mem_append_left _ hs))
    rw [show decide (min r.height last.height < s.height ∧ s.height < max r.height last.height) =
      true from decide_eq_true between] at actual
    simpa only [Bool.true_and, Bool.not_eq_true'] using actual
  · rintro ⟨pre,last,valid,read,clear⟩
    obtain ⟨before,ending,checked,reads,high⟩ := check_append_west_of_clear_finish valid clear
    exact ⟨before,ending,checked,reads.trans (congrArg (· ++ [.west]) read),high⟩

/-- A terminal east or west turn can be added to any checked ray diagram.
Spacing its coordinates leaves room for the new unmarked run beside
the old endpoint without changing any of the old checks. -/
theorem exists_check_append_turn {runs : List Run} (valid : check runs = true) (east : Bool) :
    ∃ result : List Run, word result = word runs ++ [if east then .east else .west] ∧
      check result = true := by
  have nonempty : runs ≠ [] := fun eq => by rw [eq] at valid; cases valid
  obtain ⟨past, r, rfl⟩ : ∃ past r, runs = past ++ [r] :=
    ⟨runs.dropLast, runs.getLast nonempty, (List.dropLast_append_getLast nonempty).symm⟩
  obtain ⟨before, last, reads, checked, _⟩ := check_append_turn valid east
  exact ⟨before ++ [last], reads, checked⟩

/-- Appending a turn to a drawing with an extreme start preserves
the strict separation of that start from every later run. -/
theorem exists_check_append_turn_of_extreme_start {head : Run} {tail : List Run}
    (valid : check (head :: tail) = true) (east : Bool)
    (extreme : ∀ s ∈ tail, if head.forward then head.start < s.left else s.right < head.start) :
    ∃ (first : Run) (rest : List Run), check (first :: rest) = true ∧
      word (first :: rest) = word (head :: tail) ++ [if east then .east else .west] ∧
      ∀ s ∈ rest, if first.forward then first.start < s.left else s.right < first.start := by
  obtain ⟨pre,last,read⟩ : ∃ pre last, head :: tail = pre ++ [last] :=
    ⟨(head :: tail).dropLast,(head :: tail).getLast (by simp),(List.dropLast_append_getLast _).symm⟩
  obtain ⟨checked,tag⟩ := check_append_scaled_turn (read ▸ valid) east
  let added := terminalRun (terminalScale last) (terminalTurnLevel last east)
  have runs : (head :: tail).map terminalScale = pre.map terminalScale ++ [terminalScale last] := by
    rw [read,List.map_append,List.map_singleton]
  change check ((pre.map terminalScale ++ [terminalScale last]) ++ [added]) = true at checked
  change word ((pre.map terminalScale ++ [terminalScale last]) ++ [added]) = _ at tag
  rw [← runs] at checked tag
  refine ⟨terminalScale head,tail.map terminalScale ++ [added],checked,tag.trans ?_,?_⟩
  · rw [← read]
  have start : (terminalScale head).start = 3 * head.start := rfl
  have dir (s : Run) : (terminalScale s).forward = s.forward := by
    change decide (3 * s.start < 3 * s.finish) = decide (s.start < s.finish)
    by_cases lt : s.start < s.finish
    · simp [lt,show 3 * s.start < 3 * s.finish by omega]
    · simp [lt,show ¬ 3 * s.start < 3 * s.finish by omega]
  have left (s : Run) : (terminalScale s).left = 3 * s.left := by
    change min (3 * s.start) (3 * s.finish) = 3 * min s.start s.finish
    omega
  have right (s : Run) : (terminalScale s).right = 3 * s.right := by
    change max (3 * s.start) (3 * s.finish) = 3 * max s.start s.finish
    omega
  intro s mem
  rw [dir,start]
  rcases List.mem_append.mp mem with old | singleton
  · obtain ⟨r,hr,rfl⟩ := List.mem_map.mp old
    have distance := extreme r hr
    rw [left,right]
    cases face : head.forward <;> simp [face] at distance ⊢ <;> omega
  obtain rfl := List.mem_singleton.mp singleton
  have lastMem : last ∈ head :: tail := by rw [read]; simp
  have ordered := List.all_eq_true.mp (RunConditions.of_check valid).ordered last lastMem
  have ne := last.start_ne_finish ordered
  have endPoint : added.finish =
      if last.forward then 3 * last.finish - 1 else 3 * last.finish + 1 := by
    simp only [added,terminalRun,dir]
    rfl
  have beginPoint : added.start = 3 * last.finish := rfl
  have leftEdge : added.left = min added.start added.finish := rfl
  have rightEdge : added.right = max added.start added.finish := rfl
  rw [leftEdge,rightEdge,beginPoint,endPoint]
  rcases List.mem_cons.mp lastMem with rfl | inTail
  · cases face : last.forward
    · have order := of_decide_eq_false face
      simp only [Bool.false_eq_true,ite_false]
      change ¬ last.start < last.finish at order
      omega
    · have order := of_decide_eq_true face
      change last.start < last.finish at order
      simp only [ite_true]
      omega
  · have distance := extreme last inTail
    cases heading : head.forward <;> cases ending : last.forward <;>
      simp [heading,Run.left,Run.right] at distance ⊢ <;> omega

/-- A turn prepended to a checked drawing can preserve its extreme
finish. Reverse the drawing, add the short turn at the other end, and
reverse it back. -/
theorem exists_check_prepend_turn_of_extreme_finish
    {pre : List Run} {last : Run}
    (checked : check (pre ++ [last]) = true) (east : Bool)
    (extreme : ∀ s ∈ pre, if last.forward then s.right < last.finish else last.finish < s.left) :
    ∃ before ending, check (before ++ [ending]) = true ∧
      word (before ++ [ending]) =
        (if east then Junction.east else .west) :: word (pre ++ [last]) ∧
      ∀ s ∈ before, if ending.forward then s.right < ending.finish else ending.finish < s.left := by
  obtain ⟨head,tail,backwards,backRead,start⟩ :=
    exists_check_reverseWord_of_extreme_finish checked extreme
  obtain ⟨first,rest,extended,extRead,firstExtreme⟩ :=
    exists_check_append_turn_of_extreme_start backwards (!east) start
  obtain ⟨before,ending,valid,read,endingExtreme⟩ :=
    exists_check_reverseWord_of_extreme_start
      (RunConnections.of_check extended) (RunConditions.of_check extended) firstExtreme
  refine ⟨before,ending,valid,?_,endingExtreme⟩
  rw [read,extRead,backRead,reverseWord_append,reverseWord_reverseWord]
  cases east <;> rfl

private theorem adjacent_without_final_endpoint {xs : List Nat} {a b finish : Nat}
    (adjacent : (a,b) ∈ (xs ++ [finish]).zip (xs ++ [finish]).tail)
    (away : b ≠ finish) : (a,b) ∈ xs.zip xs.tail := by
  rw [zip_tail_snoc] at adjacent
  rcases List.mem_append.mp adjacent with kept | endPair
  · exact kept
  · obtain ⟨p,_,eq⟩ := List.mem_map.mp endPair
    exact (away (congrArg Prod.snd eq).symm).elim

private theorem adjacent_swap_of_reverse {xs : List Nat} {a b : Nat}
    (pair : (a,b) ∈ xs.reverse.zip xs.reverse.tail) : (b,a) ∈ xs.zip xs.tail := by
  obtain ⟨pre,post,reads⟩ := (adjacent_iff _ _ _).mp pair
  refine (adjacent_iff _ _ _).mpr ⟨post.reverse,pre.reverse,?_⟩
  simpa [List.reverse_append,List.reverse_cons,List.append_assoc] using congrArg List.reverse reads

private theorem segments_before_trimmed_finish {r : Run} {keep drop : List Mark}
    (marks : r.marks = keep ++ drop) {a b : Nat}
    (segment : (a,b) ∈ ({r with marks := keep} : Run).segments)
    (aAway : a ≠ r.finish) (bAway : b ≠ r.finish) : (a,b) ∈ r.segments := by
  let s : Run := {r with marks := keep}
  let points := r.start :: keep.map Prod.fst
  have before : s.points = points ++ [r.finish] := by simp [s,points,Run.points]
  have after : r.points = points ++ (drop.map Prod.fst ++ [r.finish]) := by
    simp [Run.points,marks,points,List.append_assoc]
  have extend {u v : Nat} (pair : (u,v) ∈ points.zip points.tail) :
      (u,v) ∈ r.points.zip r.points.tail := by
    obtain ⟨pre,post,reads⟩ := (adjacent_iff _ _ _).mp pair
    exact (adjacent_iff _ _ _).mpr ⟨pre,post ++ (drop.map Prod.fst ++ [r.finish]),by
      rw [after,reads]
      simp [List.append_assoc]⟩
  have face : s.forward = r.forward := rfl
  change (a,b) ∈ s.segments at segment
  cases heading : r.forward
  · rw [Run.segments,face,heading] at segment
    rw [Run.segments,heading]
    have ordered : (b,a) ∈ s.points.zip s.points.tail := adjacent_swap_of_reverse segment
    rw [before] at ordered
    exact adjacent_swap_of_reverse (xs := r.points.reverse)
      (by simpa using extend (adjacent_without_final_endpoint ordered aAway))
  · rw [Run.segments,face,heading] at segment
    rw [Run.segments,heading]
    change (a,b) ∈ s.points.zip s.points.tail at segment
    rw [before] at segment
    exact extend (adjacent_without_final_endpoint segment bAway)

/-- Deleting exposed rays from the end of the last run leaves all
checks valid except possibly the balance at its new terminal gap. -/
theorem trim_exposed_final_rays {past : List Run} {r : Run} {keep drop : List Mark}
    (checked : check (past ++ [r]) = true) (marks : r.marks = keep ++ drop)
    (exposed : ∀ m ∈ drop, ∀ s ∈ past, r.height < s.height → s.covers m.1 = false) :
    let short : Run := {r with marks := keep}
    simpleCenterline (past ++ [short]) = true ∧ matchingRays (past ++ [short]) = true ∧
      BalancedAwayFromFinish past short ∧
      word (past ++ [r]) = word (past ++ [short]) ++
        drop.map (fun m => if m.2 = .north then Junction.north else Junction.south) := by
  let short : Run := {r with marks := keep}
  dsimp only
  have ordered : r.wellOrdered = true :=
    List.all_eq_true.mp (ordered_of_check checked) _ (List.mem_append_right _ (List.mem_singleton_self r))
  have geometry : short.forward = r.forward := rfl
  have points : short.points.Sublist r.points := by
    simp [short,Run.points,marks,List.append_assoc]
  have shortOrdered : short.wellOrdered = true := by
    have each := r.pointsLeftToRight_increasing ordered
    apply List.all_eq_true.mpr
    intro p member
    change (if short.forward then decide (p.1 < p.2) else decide (p.2 < p.1)) = true
    rw [geometry]
    cases heading : r.forward
    · have rev : r.points.reverse.Pairwise (· < ·) := by
        simpa only [Run.pointsLeftToRight,heading,Bool.false_eq_true,↓reduceIte] using each
      have back : r.points.Pairwise (fun a b => b < a) := List.pairwise_reverse.mp rev
      have edge := rel_of_adjacent (back.sublist points) member
      simpa only [heading,Bool.false_eq_true,↓reduceIte,decide_eq_true_eq] using edge
    · have forward : r.points.Pairwise (· < ·) := by
        simpa only [Run.pointsLeftToRight,heading,↓reduceIte] using each
      have edge := rel_of_adjacent (forward.sublist points) member
      simpa only [heading,↓reduceIte,decide_eq_true_eq] using edge
  have sameJoins (a b : Run) : joins (past ++ [short]) a b = joins (past ++ [r]) a b := by
    simp [joins,List.all_append,short,Run.covers,Run.left,Run.right]
  have simple : simpleCenterline (past ++ [short]) = true := by
    have old := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp checked).1).1
    simp only [simpleCenterline,Bool.and_eq_true,decide_eq_true_eq] at old ⊢
    obtain ⟨⟨⟨⟨⟨⟨nonempty,heading⟩,sorted⟩,levels⟩,stations⟩,joined⟩,stationClear⟩ := old
    refine ⟨⟨⟨⟨⟨⟨by simp,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩
    · cases past <;> simpa [geometry] using heading
    · simpa [List.all_append,shortOrdered,ordered] using sorted
    · simpa only [List.map_append,List.map_cons,List.map_nil,short] using levels
    · rw [stationAbscissas_snoc] at stations ⊢
      cases past <;> exact stations
    · rw [zip_tail_snoc] at joined ⊢
      simp only [List.all_append,List.all_map,Bool.and_eq_true] at joined ⊢
      refine ⟨?_,?_⟩
      · apply List.all_eq_true.mpr
        rintro ⟨a,b⟩ mem
        rw [sameJoins]
        exact List.all_eq_true.mp joined.1 (a,b) mem
      · apply List.all_eq_true.mpr
        intro a mem
        have same : joins (past ++ [short]) a short = joins (past ++ [r]) a r := by
          rw [sameJoins]
          rfl
        exact same.trans (List.all_eq_true.mp joined.2 a mem)
    · have stationsSame : stationAbscissas (past ++ [short]) = stationAbscissas (past ++ [r]) := by
        rw [stationAbscissas_snoc,stationAbscissas_snoc]
        cases past <;> rfl
      rw [stationsSame]
      apply List.all_eq_true.mpr
      intro s mem
      apply List.all_eq_true.mpr
      intro m atS
      rcases List.mem_append.mp mem with oldRun | current
      · exact List.all_eq_true.mp (List.all_eq_true.mp stationClear s (List.mem_append_left _ oldRun)) m atS
      · obtain rfl := List.mem_singleton.mp current
        apply List.all_eq_true.mp (List.all_eq_true.mp stationClear r (List.mem_append_right _ (by simp))) m
        rw [marks]
        exact List.mem_append_left _ atS
  have oldMarks {top : Run} {m : Mark} (ht : top ∈ past ++ [short]) (hm : m ∈ top.marks) :
      ∃ high ∈ past ++ [r], high.height = top.height ∧ m ∈ high.marks := by
    rcases List.mem_append.mp ht with old | last
    · exact ⟨top,List.mem_append_left _ old,rfl,hm⟩
    · obtain rfl := List.mem_singleton.mp last
      refine ⟨r,List.mem_append_right _ (by simp),rfl,?_⟩
      rw [marks]
      exact List.mem_append_left _ hm
  have matching : matchingRays (past ++ [short]) = true := by
    simp only [matchingRays,List.all_eq_true]
    intro top ht m hm low hl
    by_cases cond : low.height < top.height ∧ low.covers m.1 = true
    · obtain ⟨high,oldHigh,heightEq,oldMark⟩ := oldMarks ht hm
      have matched : m ∈ low.marks := by
        rcases List.mem_append.mp hl with old | last
        · exact match_of_check checked oldHigh (List.mem_append_left _ old) oldMark
            (heightEq.symm ▸ cond.1) cond.2
        · obtain rfl := List.mem_singleton.mp last
          have before : r.height < high.height := heightEq.symm ▸ cond.1
          have old := match_of_check checked oldHigh (List.mem_append_right _ (List.mem_singleton_self r))
            oldMark before cond.2
          rw [marks] at old
          apply (List.mem_append.mp old).resolve_right
          intro removed
          rcases List.mem_append.mp oldHigh with earlier | eq
          · have order := List.all_eq_true.mp (ordered_of_check checked) high oldHigh
            have inside := high.mark_inside order oldMark
            have covers : high.covers m.1 = true := by simp [Run.covers,inside.1.le,inside.2.le]
            exact Bool.noConfusion ((exposed m removed high earlier before).symm.trans covers)
          · exact (Nat.lt_irrefl _ (List.mem_singleton.mp eq ▸ before)).elim
      simp [cond.1,cond.2,matched]
    · simp [cond]
  have constrainedEq (top : Run) (a b : Nat) :
      constrained (past ++ [short]) top a b = constrained (past ++ [r]) top a b := by
    apply Bool.eq_iff_iff.mpr
    rw [constrained_iff,constrained_iff]
    constructor <;> intro cover x lo hi
    · obtain ⟨s,mem,below,left,right⟩ := cover x lo hi
      rcases List.mem_append.mp mem with old | last
      · exact ⟨s,List.mem_append_left _ old,below,left,right⟩
      · obtain rfl := List.mem_singleton.mp last
        exact ⟨r,List.mem_append_right _ (by simp),below,left,right⟩
    · obtain ⟨s,mem,below,left,right⟩ := cover x lo hi
      rcases List.mem_append.mp mem with old | last
      · exact ⟨s,List.mem_append_left _ old,below,left,right⟩
      · obtain rfl := List.mem_singleton.mp last
        exact ⟨short,List.mem_append_right _ (by simp),below,left,right⟩
  have seenEq (low high : Run) (x : Nat) :
      visible (past ++ [short]) low high x = visible (past ++ [r]) low high x := by
    simp [visible,List.any_append,short,Run.covers,Run.left,Run.right]
  have balanceEq (high : Run) (hh : high ∈ past ++ [r]) (a b : Nat) :
      visibleBalance (past ++ [short]) high a b = visibleBalance (past ++ [r]) high a b := by
    have removed : (drop.filter (fun (x,_) => a < x && x < b && visible (past ++ [r]) r high x)) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro m mm
      by_cases h : visible (past ++ [r]) r high m.1 = true
      · rcases List.mem_append.mp hh with earlier | eq
        · have h' := h
          simp only [visible,Bool.and_eq_true,decide_eq_true_eq] at h'
          exact Bool.noConfusion ((exposed m mm high earlier h'.1.1).symm.trans h'.1.2)
        · obtain rfl := List.mem_singleton.mp eq
          simp [visible] at h
      · have no : visible (past ++ [r]) r high m.1 = false := Bool.eq_false_iff.mpr h
        simp [no]
    simp only [visibleBalance,List.map_append,List.sum_append,List.map_cons,List.map_nil,
      List.sum_cons,List.sum_nil,Int.add_zero,seenEq]
    change _ + balanceWhere (fun (x,_) => a < x && x < b && visible (past ++ [r]) r high x) keep = _
    simp only [balanceWhere,marks,List.filter_append,removed,List.append_nil]
  have balanced : BalancedAwayFromFinish past short := by
    constructor
    · intro s sm a b seg covered
      have present : s ∈ past ++ [r] := List.mem_append_left _ sm
      rw [balanceEq s present]
      exact balance_of_check checked present seg (constrainedEq s a b ▸ covered)
    · intro a b seg start finish covered
      have old := segments_before_trimmed_finish marks seg start finish
      have balanceShort : visibleBalance (past ++ [short]) short a b =
          visibleBalance (past ++ [short]) r a b := rfl
      have coveredShort : constrained (past ++ [short]) short a b =
          constrained (past ++ [short]) r a b := rfl
      rw [balanceShort,balanceEq r (List.mem_append_right _ (by simp))]
      exact balance_of_check checked (List.mem_append_right _ (by simp)) old
        ((coveredShort.trans (constrainedEq r a b)) ▸ covered)
  refine ⟨simple,matching,balanced,?_⟩
  cases past with
  | nil => simp [word,marks]
  | cons head tail =>
    have nonempty : head :: tail ≠ [] := by simp
    obtain ⟨before,last,reads⟩ : ∃ before last, head :: tail = before ++ [last] :=
      ⟨(head :: tail).dropLast,(head :: tail).getLast nonempty,
        (List.dropLast_append_getLast nonempty).symm⟩
    rw [reads,word_snoc_run,word_snoc_run]
    simp [marks,List.append_assoc]

/-- A last gap with an uncovered point stays unconstrained after
erasing exposed final rays. The run's endpoints need not move. -/
theorem check_trim_exposed_rays_of_uncovered_finish
    {past : List Run} {r : Run} {keep drop : List Mark} {lo hi : Nat}
    (checked : check (past ++ [r]) = true) (marks : r.marks = keep ++ drop)
    (exposed : ∀ m ∈ drop, ∀ s ∈ past, r.height < s.height → s.covers m.1 = false)
    (terminal : (lo,hi) ∈ r.segments) (atFinish : lo = r.finish ∨ hi = r.finish)
    (uncovered : constrained (past ++ [r]) r lo hi = false) :
    let short : Run := {r with marks := keep}
    check (past ++ [short]) = true ∧
      word (past ++ [r]) = word (past ++ [short]) ++
        drop.map (fun m => if m.2 = .north then Junction.north else Junction.south) := by
  let short : Run := {r with marks := keep}
  obtain ⟨simple,matching,balanced,reads⟩ := trim_exposed_final_rays checked marks exposed
  have oldOrdered : r.wellOrdered = true :=
    List.all_eq_true.mp (ordered_of_check checked) _ (List.mem_append_right _ (List.mem_singleton_self r))
  have shortOrdered : short.wellOrdered = true := by
    have sorted := (by
      simp only [simpleCenterline,Bool.and_eq_true] at simple
      exact simple.1.1.1.1.2 : (past ++ [short]).all Run.wellOrdered = true)
    exact List.all_eq_true.mp sorted _ (List.mem_append_right _ (List.mem_singleton_self short))
  have retained (p : Nat) (mem : p ∈ short.points) : p ∈ r.points := by
    have subset : short.points.Sublist r.points := by simp [short,Run.points,marks,List.append_assoc]
    exact subset.subset mem
  have boundary (a b : Nat) (gap : (a,b) ∈ short.segments)
      (endGap : a = short.finish ∨ b = short.finish) : a ≤ lo ∧ hi ≤ b := by
    have oldWidth := r.segment_lt oldOrdered terminal
    have newWidth := short.segment_lt shortOrdered gap
    have oldBounds := r.segment_endpoints_mem terminal
    have newBounds := short.segment_endpoints_mem gap
    have beforeLo := r.point_between_edges oldOrdered oldBounds.1
    have beforeHi := r.point_between_edges oldOrdered oldBounds.2
    have beforeA := r.point_between_edges oldOrdered (retained a newBounds.1)
    have beforeB := r.point_between_edges oldOrdered (retained b newBounds.2)
    have outside (p : Nat) (pm : p ∈ short.points) := r.no_point_inside_segment oldOrdered terminal (retained p pm)
    have sameFinish : short.finish = r.finish := rfl
    simp only [sameFinish] at endGap
    obtain atLo | atHi := atFinish <;> rcases endGap with atA | atB
    · exact ⟨atA.trans_le atLo.ge,by
        by_contra! tooSmall
        exact outside b newBounds.2 ⟨atLo.trans_lt (atA.symm.trans_lt newWidth),tooSmall⟩⟩
    · rcases le_total r.start r.finish with forward | backward
      · rw [Run.right,max_eq_right forward] at beforeHi
        omega
      · rw [Run.left,min_eq_right backward] at beforeA
        omega
    · rcases le_total r.start r.finish with forward | backward
      · rw [Run.right,max_eq_right forward] at beforeB
        omega
      · rw [Run.left,min_eq_right backward] at beforeLo
        omega
    · exact ⟨by
        by_contra! tooLarge
        exact outside a newBounds.1 ⟨tooLarge,newWidth.trans_le (atB.trans_le atHi.ge)⟩,
        atHi.trans_le atB.ge⟩
  change BalancedAwayFromFinish past short at balanced
  refine ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨simple,matching⟩,?_⟩,reads⟩
  apply List.all_eq_true.mpr
  intro s sm
  apply List.all_eq_true.mpr
  rintro ⟨a,b⟩ seg
  change (!constrained (past ++ [short]) s a b || visibleBalance (past ++ [short]) s a b == 0) = true
  by_cases cover : constrained (past ++ [short]) s a b = true
  · rcases List.mem_append.mp sm with old | last
    · rw [cover,balanced.1 s old a b seg cover]
      rfl
    · obtain rfl := List.mem_singleton.mp last
      by_cases endGap : a = short.finish ∨ b = short.finish
      · obtain ⟨left,right⟩ := boundary a b seg endGap
        have implied : constrained (past ++ [r]) r lo hi = true := (constrained_iff _ _ _ _).mpr (by
          intro x lx xh
          obtain ⟨t,mem,lower,starts,ends⟩ :=
            (constrained_iff _ _ _ _).mp cover x (left.trans lx) (xh.trans_le right)
          have earlier := (List.mem_append.mp mem).resolve_right (fun only =>
            (lower.ne (congrArg Run.height (List.mem_singleton.mp only))))
          exact ⟨t,List.mem_append_left _ earlier,lower,starts,ends⟩)
        exact Bool.noConfusion (uncovered.symm.trans implied)
      · rw [cover,balanced.2 a b seg (not_or.mp endGap).1 (not_or.mp endGap).2 cover]
        rfl
  · simp [Bool.eq_false_iff.mpr cover]

private theorem adjacent_replace_terminal_endpoint {xs : List Nat} {a x y : Nat}
    (pair : (a,x) ∈ (xs ++ [x]).zip (xs ++ [x]).tail)
    (fresh : x ∉ xs) : (a,y) ∈ (xs ++ [y]).zip (xs ++ [y]).tail := by
  rw [zip_tail_snoc] at pair ⊢
  rcases List.mem_append.mp pair with internal | last
  · exact (fresh (List.mem_of_mem_tail (List.of_mem_zip internal).2)).elim
  · obtain ⟨p,pm,same⟩ := List.mem_map.mp last
    exact List.mem_append_right _ (List.mem_map.mpr ⟨p,pm,by cases same; rfl⟩)

/-- Clip the terminal ray when every higher run is disjoint from the
part removed from the end of the run. -/
theorem check_clip_before_exposed_final_ray
    {past : List Run} {r : Run} {keep : List Mark} {m : Mark} {finish : Nat}
    (checked : check (past ++ [r]) = true)
    (marks : r.marks = keep ++ [m])
    (before : if r.forward then finish < m.1 else m.1 < finish)
    (near : ∀ x ∈ abscissas (past ++ [r]),
      if r.forward then x < finish ∨ m.1 ≤ x else x ≤ m.1 ∨ finish < x)
    (clear : ∀ s ∈ past, r.height < s.height → ∀ x, s.left ≤ x → x ≤ s.right →
      if r.forward then x < finish ∨ r.finish < x else x < r.finish ∨ finish < x) :
    let clipped : Run := {r with finish := finish, marks := keep}
    check (past ++ [clipped]) = true ∧
      word (past ++ [r]) = word (past ++ [clipped]) ++
        [if m.2 = .north then Junction.north else Junction.south] := by
  let short : Run := {r with marks := keep}
  let clipped := short.withFinish finish
  let pts := r.start :: keep.map Prod.fst
  have oldPoints : r.points = pts ++ [m.1,r.finish] := by simp [Run.points,marks,pts,List.append_assoc]
  have shortPoints : short.points = pts ++ [r.finish] := by simp [short,Run.points,pts]
  have newPoints : clipped.points = pts ++ [finish] := by simp [clipped,short,Run.withFinish,Run.points,pts]
  have oldOrdered := List.all_eq_true.mp (ordered_of_check checked) r (List.mem_append_right _ (by simp))
  have fits : ∀ x ∈ pts, if r.forward then x < finish else finish < x := by
    have paths := r.pointsLeftToRight_increasing oldOrdered
    have beforeM {x : Nat} (mem : x ∈ pts) : if r.forward then x < m.1 else m.1 < x := by
      cases face : r.forward
      · have ord : r.points.Pairwise (fun a b => b < a) := List.pairwise_reverse.mp
          (by simpa only [Run.pointsLeftToRight,face,Bool.false_eq_true,↓reduceIte] using paths)
        rw [oldPoints,List.pairwise_append] at ord
        exact (ord.2.2 x mem m.1 (by simp))
      · have ord : r.points.Pairwise (· < ·) := by
          simpa only [Run.pointsLeftToRight,face,↓reduceIte] using paths
        rw [oldPoints,List.pairwise_append] at ord
        exact (ord.2.2 x mem m.1 (by simp))
    intro x mem
    have fromOld := List.mem_flatMap.mpr (⟨r,List.mem_append_right _ (by simp),
      oldPoints.symm ▸ List.mem_append_left _ mem⟩ : ∃ u ∈ past ++ [r], x ∈ u.points)
    have range := near x fromOld
    have pastM := beforeM mem
    cases face : r.forward <;> simp only [face,Bool.false_eq_true,↓reduceIte] at range pastM ⊢ <;> omega
  have unused : finish ∉ abscissas (past ++ [r]) := by
    intro mem
    have range := near finish mem
    cases face : r.forward <;> simp only [face,Bool.false_eq_true,↓reduceIte] at before range <;> omega
  have mIn : m ∈ r.marks := by simp [marks]
  have markBound := r.mark_inside oldOrdered mIn
  have oldAfter : if r.forward then m.1 < r.finish else r.finish < m.1 := by
    cases head : r.forward
    · have back : r.finish ≤ r.start := Nat.le_of_not_gt (of_decide_eq_false head)
      simpa only [head, Bool.false_eq_true, ↓reduceIte, Run.left, min_eq_right back] using markBound.1
    · have forward : r.start ≤ r.finish := (of_decide_eq_true head : r.start < r.finish).le
      simpa only [head, ↓reduceIte, Run.right, max_eq_right forward] using markBound.2
  have inward : if r.forward then finish ≤ r.finish else r.finish ≤ finish := by
    cases head : r.forward <;> simp only [head, Bool.false_eq_true, ↓reduceIte]
      at before oldAfter ⊢ <;> omega
  have exposed : ∀ k ∈ [m], ∀ s ∈ past, r.height < s.height → s.covers k.1 = false := by
    intro k km s sm low
    have eq : k = m := List.mem_singleton.mp km
    subst k
    apply Bool.eq_false_iff.mpr
    intro cover
    simp only [Run.covers, Bool.and_eq_true, decide_eq_true_eq] at cover
    have apart := clear s sm low m.1 cover.1 cover.2
    cases head : r.forward <;> simp only [head, Bool.false_eq_true, ↓reduceIte]
      at before oldAfter apart <;> omega
  obtain ⟨simple,matching,balanced,reads⟩ := trim_exposed_final_rays checked marks exposed
  have after : ∀ x ∈ short.points, x ≠ short.finish → if short.forward then x < finish else finish < x := by
    intro x mem different
    rw [shortPoints,List.mem_append,List.mem_singleton] at mem
    exact fits x (mem.resolve_right different)
  have unusedShort : finish ∉ abscissas (past ++ [short]) := by
    intro mem
    apply unused
    obtain ⟨s,sm,atS⟩ := List.mem_flatMap.mp mem
    rcases List.mem_append.mp sm with old | last
    · exact List.mem_flatMap.mpr ⟨s,List.mem_append_left _ old,atS⟩
    · obtain rfl := List.mem_singleton.mp last
      refine List.mem_flatMap.mpr ⟨r,List.mem_append_right _ (by simp),?_⟩
      rw [shortPoints,List.mem_append,List.mem_singleton] at atS
      rw [oldPoints]
      exact List.mem_append.mpr (atS.imp id (fun eq => by simp [eq]))
  have fresh : finish ∉ pts := by
    intro mem
    have impossible := fits finish mem
    cases face : r.forward <;> simp [face] at impossible
  have oldAdjacent {p : Nat} (pair : (p,finish) ∈ clipped.points.zip clipped.points.tail) :
      (p,m.1) ∈ r.points.zip r.points.tail := by
    rw [newPoints] at pair
    have atM := adjacent_replace_terminal_endpoint pair fresh (y := m.1)
    obtain ⟨pre,post,eq⟩ := (adjacent_iff _ _ _).mp atM
    apply (adjacent_iff _ _ _).mpr
    refine ⟨pre,post ++ [r.finish],?_⟩
    rw [oldPoints,show [m.1,r.finish] = [m.1] ++ [r.finish] from rfl,← List.append_assoc,eq]
    simp [List.append_assoc]
  have orderShort : short.wellOrdered = true := by
    have checkedOrder := simple
    simp only [simpleCenterline,Bool.and_eq_true] at checkedOrder
    apply List.all_eq_true.mp checkedOrder.1.1.1.1.2 short
    exact List.mem_append_right _ (List.mem_singleton.mpr rfl)
  have orderClipped : clipped.wellOrdered = true := by
    change (short.withFinish finish).wellOrdered = true
    rw [← withFinish_reindex orderShort finish,(finishMap_order_of_clear_finish orderShort after).wellOrdered
      List.mem_cons_self]
    exact orderShort
  have newValid : check (past ++ [clipped]) = true := by
    apply check_shrink_finish_of_clear_upper simple matching after unusedShort inward clear balanced
    intro a b gap endGap covered
    change (a,b) ∈ clipped.segments at gap
    let low := if r.forward then a else m.1
    let high := if r.forward then m.1 else b
    have atEnd : if r.forward then b = finish else a = finish := by
      have left := (clipped.segment_endpoints_mem gap).1
      have right := (clipped.segment_endpoints_mem gap).2
      have possible (x : Nat) (hm : x ∈ clipped.points) (ne : x ≠ finish) :=
        fits x ((List.mem_append.mp (newPoints ▸ hm)).resolve_right
          (fun h => ne (List.mem_singleton.mp h)))
      have width := clipped.segment_lt orderClipped gap
      cases face : r.forward
      · rcases endGap with eq | eq
        · exact eq
        · have h := possible a left (by omega)
          simp only [face,Bool.false_eq_true,↓reduceIte] at h
          omega
      · rcases endGap with eq | eq
        · have h := possible b right (by omega)
          simp only [face,↓reduceIte] at h
          omega
        · exact eq
    have clippedDir : clipped.forward = r.forward := by
      have beforeAll := fits r.start (by simp [pts])
      cases face : r.forward <;>
        simp only [face,Bool.false_eq_true,↓reduceIte] at beforeAll
      · exact decide_eq_false beforeAll.not_gt
      · exact decide_eq_true beforeAll
    have oldGap : (low,high) ∈ r.segments := by
      cases face : r.forward
      · simp only [face,Bool.false_eq_true,↓reduceIte] at atEnd
        simp only [low,high,face,Bool.false_eq_true,↓reduceIte,Run.segments] at ⊢
        rw [Run.segments,clippedDir,face] at gap
        rw [atEnd] at gap
        exact adjacent_swap_of_reverse (xs := r.points.reverse)
          (by simpa using oldAdjacent (adjacent_swap_of_reverse gap))
      · simp only [face,↓reduceIte] at atEnd
        simp only [low,high,face,↓reduceIte,Run.segments] at ⊢
        rw [Run.segments,clippedDir,face] at gap
        rw [atEnd] at gap
        exact oldAdjacent gap
    have coordNear (s : Run) (mem : s ∈ past) (x : Nat) (hx : x ∈ s.points) :=
      near x (List.mem_flatMap.mpr ⟨s,List.mem_append_left _ mem,hx⟩)
    have newWidth := clipped.segment_lt orderClipped gap
    have coverBefore : constrained (past ++ [r]) r low high = true := (constrained_iff _ _ _ _).mpr (by
      intro x lx xh
      have existsLower (u : Nat) (left : a ≤ u) (right : u < b) :
          ∃ s ∈ past, s.height < r.height ∧ s.left ≤ u ∧ u < s.right := by
        obtain ⟨s,mem,h⟩ := (constrained_iff _ _ _ _).mp covered u left right
        rcases List.mem_append.mp mem with old | last
        · exact ⟨s,old,h⟩
        · exact ((Nat.lt_irrefl _) (List.mem_singleton.mp last ▸ h.1)).elim
      cases face : r.forward
      · simp only [low,high,face,Bool.false_eq_true,↓reduceIte] at lx xh atEnd
        obtain ⟨s,mem,below,starts,ends⟩ := existsLower (max x finish) (by omega) (by omega)
        have nearLeft := coordNear s mem s.left (Run.mem_pointsLeftToRight.mp (by simp [Run.pointsLeftToRight_eq]))
        simp only [face,Bool.false_eq_true,↓reduceIte] at nearLeft
        have startsX : s.left ≤ x := by omega
        exact ⟨s,List.mem_append_left _ mem,below,startsX,by omega⟩
      · simp only [low,high,face,↓reduceIte] at lx xh atEnd
        obtain ⟨s,mem,below,starts,ends⟩ := existsLower (min x (finish-1)) (by omega) (by omega)
        have nearRight := coordNear s mem s.right (Run.mem_pointsLeftToRight.mp (by simp [Run.pointsLeftToRight_eq]))
        simp only [face,↓reduceIte] at nearRight
        have endsX : x < s.right := by omega
        exact ⟨s,List.mem_append_left _ mem,below,by omega,endsX⟩)
    have original := balance_of_check checked (List.mem_append_right _ (List.mem_singleton_self r)) oldGap coverBefore
    change visibleBalance (past ++ [clipped]) clipped a b = 0
    rw [visibleBalance_without_highest past a b (last := clipped) le_rfl]
    rw [visibleBalance_without_highest past low high (last := r) le_rfl] at original
    have same : visibleBalance past clipped a b = visibleBalance past r low high := by
      unfold visibleBalance
      congr 1
      apply List.map_congr_left
      intro s mem
      unfold balanceWhere
      congr 2
      apply List.filter_congr
      intro p pm
      have nearMark := coordNear s mem p.1 (List.mem_cons_of_mem _
        (List.mem_append_left _ (List.mem_map_of_mem pm)))
      have bounds : (a < p.1 ∧ p.1 < b) ↔ (low < p.1 ∧ p.1 < high) := by
        cases face : r.forward <;>
          simp only [low,high,face,Bool.false_eq_true,↓reduceIte] at before atEnd nearMark ⊢ <;> omega
      have oldOrdered := List.all_eq_true.mp (ordered_of_check checked) r
        (List.mem_append_right _ (List.mem_singleton_self r))
      by_cases inside : a < p.1 ∧ p.1 < b
      · have inOld := bounds.mp inside
        have bridge : r.covers p.1 = true := by
          obtain ⟨lo,hi⟩ := r.segment_endpoints_mem oldGap
          simp [Run.covers,(r.point_between_edges oldOrdered lo).1.trans inOld.1.le,
            inOld.2.le.trans (r.point_between_edges oldOrdered hi).2]
        have bridge' : clipped.covers p.1 = true := by
          obtain ⟨lo,hi⟩ := clipped.segment_endpoints_mem gap
          simp [Run.covers,(clipped.point_between_edges orderClipped lo).1.trans inside.1.le,
            inside.2.le.trans (clipped.point_between_edges orderClipped hi).2]
        simp [inside.1,inside.2,inOld.1,inOld.2,visible,bridge,bridge',
          show clipped.height = r.height from rfl]
      · have out : ¬ (low < p.1 ∧ p.1 < high) := mt bounds.mpr inside
        apply Bool.eq_iff_iff.mpr
        simp only [Bool.and_eq_true,decide_eq_true_eq]
        exact ⟨fun h => (inside h.1).elim,fun h => (out h.1).elim⟩
    exact same.trans original
  change check (past ++ [clipped]) = true ∧ _
  refine ⟨newValid,?_⟩
  change word (past ++ [r]) = word (past ++ [short.withFinish finish]) ++ _
  simpa only [word_extend_finish,List.map_cons,List.map_nil] using reads

/-- Trim one exposed ray from a highest final run by placing its end
immediately before that ray. Neither the positions of the retained
markers nor their visibility to the rest of the drawing change. -/
theorem check_clip_highest_before_final_ray
    {past : List Run} {r : Run} {keep : List Mark} {m : Mark} {finish : Nat}
    (checked : check (past ++ [r]) = true)
    (highest : ∀ s ∈ past, s.height ≤ r.height)
    (marks : r.marks = keep ++ [m])
    (before : if r.forward then finish < m.1 else m.1 < finish)
    (near : ∀ x ∈ abscissas (past ++ [r]),
      if r.forward then x < finish ∨ m.1 ≤ x else x ≤ m.1 ∨ finish < x) :
    let clipped : Run := {r with finish := finish, marks := keep}
    check (past ++ [clipped]) = true ∧
      word (past ++ [r]) = word (past ++ [clipped]) ++
        [if m.2 = .north then Junction.north else Junction.south] :=
  check_clip_before_exposed_final_ray checked marks before near
    (fun s sm above => (above.not_ge (highest s sm)).elim)

/-- Trailing rays on a highest final run can be deleted and the
surviving terminal gap stretched into exposed space. -/
theorem check_trim_rays_of_highest_finish {past : List Run} {r : Run} {keep drop : List Mark}
    (checked : check (past ++ [r]) = true)
    (highest : ∀ s ∈ past, s.height ≤ r.height) (marks : r.marks = keep ++ drop) :
    let short : Run := {r with marks := keep}
    check (repairFinish past short) = true ∧
      word (past ++ [r]) = word (repairFinish past short) ++
        drop.map (fun m => if m.2 = .north then Junction.north else Junction.south) := by
  obtain ⟨simple,matched,balanced,reads⟩ := trim_exposed_final_rays checked marks
    (fun _ _ s hs lower => (lower.not_ge (highest s hs)).elim)
  dsimp only
  rw [word_repairFinish]
  exact ⟨check_repairFinish simple matched highest balanced,reads⟩

/-- Add a ray beyond the end of a drawing whose final endpoint is
already at a horizontal extreme. The extension keeps the same height. -/
theorem check_append_ray_of_extreme_finish {past : List Run} {r : Run}
    (checked : check (past ++ [r]) = true)
    (extreme : ∀ s ∈ past, if r.forward then s.right ≤ r.finish else r.finish ≤ s.left)
    (label : Ray) :
    let shift := Run.reindex (· + 3) id
    let before := past.map shift
    ∃ last, check (before ++ [last]) = true ∧ last.height = r.height ∧
      word (before ++ [last]) = word (past ++ [r]) ++
        [if label = .north then Junction.north else Junction.south] ∧
      ∀ u ∈ before, if last.forward then u.right < last.finish else last.finish < u.left := by
  let shift := Run.reindex (· + 3) id
  let before := past.map shift
  let a := shift r
  have scaling : CoordinateOrder (past ++ [r]) (· + 3) id :=
    ⟨fun _ _ => Nat.add_lt_add_iff_right, fun _ _ => Iff.rfl⟩
  have checkedA : check (before ++ [a]) = true := by
    simpa only [List.map_append, List.map_singleton] using scaling.check_reindex.trans checked
  have readA : word (before ++ [a]) = word (past ++ [r]) := by
    simpa only [List.map_append, List.map_singleton] using scaling.word_reindex
  have sameDir : a.forward = r.forward := by simp [a, shift, Run.reindex, Run.forward]
  have bound (u : Run) (mem : u ∈ before) :
      if a.forward then u.right ≤ a.finish else a.finish ≤ u.left := by
    obtain ⟨s,sm,rfl⟩ := List.mem_map.mp mem
    rw [sameDir]
    have old := extreme s sm
    cases dir : r.forward
    · simp only [dir, Bool.false_eq_true, ↓reduceIte] at old ⊢
      change r.finish + 3 ≤ min (s.start + 3) (s.finish + 3)
      exact (Nat.add_le_add_right old 3).trans_eq (min_add_add_right s.start s.finish 3).symm
    · simp only [dir, ↓reduceIte] at old ⊢
      change max (s.start + 3) (s.finish + 3) ≤ r.finish + 3
      exact (max_add_add_right s.start s.finish 3).trans_le (Nat.add_le_add_right old 3)
  have single (s m t : Nat) (range : (s < m ∧ m < t) ∨ (t < m ∧ m < s)) :
      let tail : Run := ⟨s, t, a.height, [(m, label)]⟩
      RunConditions [tail] ∧ RunConnections [tail] := by
    let tail : Run := ⟨s, t, a.height, [(m, label)]⟩
    have ordered : tail.wellOrdered = true := by
      rcases range with ⟨sm, mt⟩ | ⟨tm, ms⟩
      · simp [tail, Run.wellOrdered, Run.points, Run.forward, sm, mt, sm.trans mt]
      · simp [tail, Run.wellOrdered, Run.points, Run.forward, tm, ms, (tm.trans ms).not_gt]
    have apart : s ≠ t ∧ m ≠ s ∧ m ≠ t := by rcases range with ⟨sm, mt⟩ | ⟨tm, ms⟩ <;> omega
    refine ⟨?_, ⟨?_, ?_, ?_⟩⟩
    · rw [RunConditions.iff_checks_against_lower]
      refine ⟨by simp, ?_⟩
      intro u hu
      obtain rfl := List.mem_singleton.mp hu
      rw [show belowHeight [tail] tail.height = [] by simp [belowHeight]]
      exact ⟨ordered, by simp, fun _ _ _ _ => by simp [visibleBalance]⟩
    · simp [stationAbscissas, apart.1]
    · intro u v uv
      simp at uv
    · intro u hu p pm
      obtain rfl := List.mem_singleton.mp hu
      obtain rfl := List.mem_singleton.mp pm
      simp [stationAbscissas, apart.2.1, apart.2.2]
  have join (s m t : Nat) (range : if a.forward then s < m ∧ m < t else t < m ∧ m < s)
      (apart : if a.forward then a.finish < s else s < a.finish) :
      ∃ last, check (before ++ [last]) = true ∧ last.height = r.height ∧
        word (before ++ [last]) = word (past ++ [r]) ++
          [if label = .north then Junction.north else Junction.south] ∧
      ∀ u ∈ before, if last.forward then u.right < last.finish else last.finish < u.left := by
    let b : Run := ⟨s, t, a.height, [(m, label)]⟩
    have bDir : b.forward = a.forward := by
      cases dir : a.forward
      · simp only [dir, Bool.false_eq_true, ↓reduceIte] at range ⊢
        exact decide_eq_false (not_lt_of_gt (range.1.trans range.2))
      · simp only [dir, ↓reduceIte] at range ⊢
        exact decide_eq_true (range.1.trans range.2)
    have tailRange : (s < m ∧ m < t) ∨ (t < m ∧ m < s) := by
      cases dir : a.forward
      · exact Or.inr (by simpa [dir] using range)
      · exact Or.inl (by simpa [dir] using range)
    obtain ⟨valid,path⟩ := single s m t tailRange
    have aEdge : if a.forward then a.right = a.finish else a.left = a.finish := by
      cases dir : a.forward
      · exact min_eq_right (Nat.le_of_not_gt (of_decide_eq_false dir))
      · exact max_eq_right (of_decide_eq_true dir).le
    have leftSide (u : Run) (mem : u ∈ before) :
        if a.forward then u.right ≤ a.right else a.left ≤ u.left := by
      have h := bound u mem
      cases dir : a.forward <;> simp [dir] at h aEdge ⊢ <;> rwa [aEdge]
    have separated : if a.forward then a.right < b.left else b.right < a.left := by
      cases dir : a.forward
      · simp only [dir, Bool.false_eq_true, ↓reduceIte] at apart range aEdge ⊢
        rw [aEdge]
        simpa [b, Run.right, max_eq_left (range.1.trans range.2).le] using apart
      · simp only [dir, ↓reduceIte] at apart range aEdge ⊢
        rw [aEdge]
        simpa [b, Run.left, min_eq_left (range.1.trans range.2).le] using apart
    have new := check_splice_at_extremes checkedA valid path bDir.symm rfl separated leftSide
      (fun _ mem => (List.not_mem_nil mem).elim) (fun _ _ _ mem => (List.not_mem_nil mem).elim)
    have reads := word_splice before [] (a := a) (b := b) rfl
    refine ⟨a.splice b,new,rfl,?_,?_⟩
    · rw [reads,readA]
      simp [word,b]
    · intro u mem
      have h := bound u mem
      cases dir : a.forward
      · simp only [dir, Bool.false_eq_true, ↓reduceIte] at h apart range
        have back := Nat.le_of_not_gt (of_decide_eq_false dir)
        have heading : (a.splice b).forward = false :=
          decide_eq_false (not_lt_of_ge (((range.1.trans range.2).trans apart).le.trans back))
        rw [heading]
        exact ((range.1.trans range.2).trans apart).trans_le h
      · simp only [dir, ↓reduceIte] at h apart range
        have heading : (a.splice b).forward = true :=
          decide_eq_true ((of_decide_eq_true dir).trans (apart.trans (range.1.trans range.2)))
        rw [heading]
        exact h.trans_lt (apart.trans (range.1.trans range.2))
  cases dir : a.forward
  · have h : 3 ≤ a.finish := by change 3 ≤ r.finish + 3; omega
    exact join (a.finish - 1) (a.finish - 2) (a.finish - 3) (by simp [dir]; omega) (by simp [dir]; omega)
  · exact join (a.finish + 1) (a.finish + 2) (a.finish + 3) (by simp [dir]) (by simp [dir])

/-- A highest final run can continue with an arbitrary ray. Stretch
its last gap into exposed space before joining the single-ray run. -/
theorem check_append_ray_of_highest_finish {past : List Run} {r : Run}
    (checked : check (past ++ [r]) = true)
    (highest : ∀ s ∈ past, s.height < r.height) (label : Ray) :
    ∃ before last, check (before ++ [last]) = true ∧
      word (before ++ [last]) = word (past ++ [r]) ++
        [if label = .north then Junction.north else Junction.south] ∧
      ∀ s ∈ before, s.height < last.height := by
  obtain ⟨before,a,valid,read,high,extreme⟩ := exists_extreme_finish_of_highest checked highest
  obtain ⟨last,valid',level,read',_⟩ := check_append_ray_of_extreme_finish valid
    (fun s mem => by
      have h := extreme s mem
      cases dir : a.forward <;> simp [dir] at h ⊢ <;> exact h.le) label
  refine ⟨before.map (Run.reindex (· + 3) id),last,valid',?_,?_⟩
  · rwa [read] at read'
  · intro s mem
    obtain ⟨u,um,rfl⟩ := List.mem_map.mp mem
    rw [level]
    exact high u um

/-- Any north/south suffix can be added to a checked diagram with a
highest final run. The extension keeps the last run highest. -/
theorem check_append_rays_of_highest_finish {past : List Run} {r : Run}
    (checked : check (past ++ [r]) = true)
    (highest : ∀ s ∈ past, s.height < r.height) (labels : List Ray) :
    ∃ before last, check (before ++ [last]) = true ∧
      word (before ++ [last]) = word (past ++ [r]) ++
        labels.map (fun label => if label = .north then Junction.north else .south) ∧
      ∀ s ∈ before, s.height < last.height := by
  induction labels generalizing past r with
  | nil => exact ⟨past, r, checked, by simp, highest⟩
  | cons label labels ih =>
    obtain ⟨before, last, valid, read, high⟩ := check_append_ray_of_highest_finish checked highest label
    obtain ⟨result, final, valid', read', high'⟩ := ih valid high
    exact ⟨result, final, valid', by simp [read', read, List.append_assoc], high'⟩

/-- An extreme endpoint can continue through arbitrary rays and west
turns, while keeping its new endpoint at an extreme. -/
theorem check_append_no_east_of_extreme_finish {past : List Run} {r : Run}
    (checked : check (past ++ [r]) = true)
    (extreme : ∀ s ∈ past, if r.forward then s.right < r.finish else r.finish < s.left)
    (suffix : List Junction) (noEast : .east ∉ suffix) :
    ∃ before last, check (before ++ [last]) = true ∧
      word (before ++ [last]) = word (past ++ [r]) ++ suffix ∧
      ∀ s ∈ before, if last.forward then s.right < last.finish else last.finish < s.left := by
  induction suffix generalizing past r with
  | nil => exact ⟨past,r,checked,by simp,extreme⟩
  | cons j js ih =>
    have step (before : List Run) (last : Run) (valid : check (before ++ [last]) = true)
        (read : word (before ++ [last]) = word (past ++ [r]) ++ [j])
        (outside : ∀ s ∈ before, if last.forward then s.right < last.finish else last.finish < s.left) :
        ∃ result final, check (result ++ [final]) = true ∧
          word (result ++ [final]) = word (past ++ [r]) ++ (j :: js) ∧
          ∀ s ∈ result, if final.forward then s.right < final.finish else final.finish < s.left := by
      obtain ⟨result,final,valid',read',outside'⟩ := ih valid outside (fun h => noEast (List.mem_cons_of_mem _ h))
      exact ⟨result,final,valid',by simp [read',read,List.append_assoc],outside'⟩
    have ray (label : Ray) (eq : j = if label = .north then .north else .south) :
        ∃ result final, check (result ++ [final]) = true ∧
          word (result ++ [final]) = word (past ++ [r]) ++ (j :: js) ∧
          ∀ s ∈ result, if final.forward then s.right < final.finish else final.finish < s.left := by
      have weak (s : Run) (mem : s ∈ past) : if r.forward then s.right ≤ r.finish else r.finish ≤ s.left := by
        have h := extreme s mem
        cases dir : r.forward <;> simp [dir] at h ⊢ <;> exact h.le
      obtain ⟨last,valid,_,read,outside⟩ := check_append_ray_of_extreme_finish checked weak label
      exact step _ last valid (by rwa [eq]) outside
    cases j with
    | east => exact (noEast List.mem_cons_self).elim
    | west =>
      obtain ⟨before,last,valid,read,_,above⟩ := check_append_spanning_west_of_extreme_finish checked extreme
      obtain ⟨result,final,valid',read',_,outside⟩ :=
        exists_extreme_finish_of_highest valid (fun s mem => (above s mem).1)
      exact step result final valid' (read'.trans read) outside
    | north => exact ray .north rfl
    | south => exact ray .south rfl

/-- A suffix of ray markers and ascending turns extends a checked
diagram with a highest final run and again leaves its final run highest. -/
theorem check_append_no_east_of_highest_finish {past : List Run} {r : Run}
    (checked : check (past ++ [r]) = true) (highest : ∀ s ∈ past, s.height < r.height)
    (suffix : List Junction) (noEast : .east ∉ suffix) :
    ∃ before last, check (before ++ [last]) = true ∧
      word (before ++ [last]) = word (past ++ [r]) ++ suffix ∧
      ∀ s ∈ before, s.height < last.height := by
  induction suffix generalizing past r with
  | nil => exact ⟨past, r, checked, by simp, highest⟩
  | cons j js ih =>
    have next (before : List Run) (last : Run) (valid : check (before ++ [last]) = true)
        (read : word (before ++ [last]) = word (past ++ [r]) ++ [j])
        (high : ∀ s ∈ before, s.height < last.height) :
        ∃ result final, check (result ++ [final]) = true ∧
          word (result ++ [final]) = word (past ++ [r]) ++ (j :: js) ∧
          ∀ s ∈ result, s.height < final.height := by
      obtain ⟨result, final, valid', reads, high'⟩ :=
        ih valid high (fun bad => noEast (List.mem_cons_of_mem _ bad))
      exact ⟨result, final, valid', by simp [reads, read, List.append_assoc], high'⟩
    cases j with
    | east => exact (noEast List.mem_cons_self).elim
    | west =>
      obtain ⟨before, last, read, valid, high⟩ := check_append_turn checked false
      exact next before last valid read (high rfl highest)
    | north =>
      obtain ⟨before, last, valid, read, high⟩ := check_append_ray_of_highest_finish checked highest .north
      exact next before last valid read high
    | south =>
      obtain ⟨before, last, valid, read, high⟩ := check_append_ray_of_highest_finish checked highest .south
      exact next before last valid read high

private theorem check_clip_scaled_of_upper_separation
    {past : List Run} {r : Run} {keep : List Mark} {m : Mark}
    (checked : check (past ++ [r]) = true)
    (separate : ∀ s ∈ past, r.height < s.height →
      s.right < min m.1 r.finish ∨ max m.1 r.finish < s.left)
    (marks : r.marks = keep ++ [m]) :
    let scale := fun x : Nat => 2 * x + 2
    let old := r.reindex scale id
    let finish := if r.forward then scale m.1 - 1 else scale m.1 + 1
    let clipped : Run := {old with finish := finish, marks := keep.map fun k => (scale k.1,k.2)}
    let shortened := past.map (Run.reindex scale id) ++ [clipped]
    check shortened = true ∧ word (past ++ [r]) = word shortened ++
      [if m.2 = .north then Junction.north else Junction.south] := by
  dsimp only
  let scale := fun x : Nat => 2 * x + 2
  let scaledPast := past.map (Run.reindex scale id)
  let old := r.reindex scale id
  let finish := if r.forward then scale m.1 - 1 else scale m.1 + 1
  let kept := keep.map fun k => (scale k.1,k.2)
  let clipped : Run := {old with finish := finish, marks := kept}
  change check (scaledPast ++ [clipped]) = true ∧
    word (past ++ [r]) = word (scaledPast ++ [clipped]) ++ _
  have order : CoordinateOrder (past ++ [r]) scale id :=
    ⟨fun _ _ => by dsimp [scale]; omega, fun _ _ => Iff.rfl⟩
  have scaledCheck : check (scaledPast ++ [old]) = true := by
    simpa only [List.map_append, List.map_singleton] using order.check_reindex.trans checked
  have scaledMarks : old.marks = kept ++ [(scale m.1,m.2)] := by
    change r.marks.map _ = _
    rw [marks, List.map_append]
    rfl
  have direction : old.forward = r.forward := by
    simp only [old, Run.reindex, Run.forward, decide_eq_decide]
    dsimp [scale]
    omega
  have before : if old.forward then finish < scale m.1 else scale m.1 < finish := by
    rw [direction]
    cases face : r.forward <;> simp only [finish, face, Bool.false_eq_true, ↓reduceIte, scale] <;> omega
  have near : ∀ x ∈ abscissas (scaledPast ++ [old]),
      if old.forward then x < finish ∨ scale m.1 ≤ x else x ≤ scale m.1 ∨ finish < x := by
    intro x mem
    obtain ⟨s, sm, xm⟩ := List.mem_flatMap.mp mem
    have image : s ∈ (past ++ [r]).map (Run.reindex scale id) := by
      simpa only [List.map_append, List.map_singleton] using sm
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp image
    have points : (t.reindex scale id).points = t.points.map scale := by
      simp only [Run.points, Run.reindex, List.map_cons, List.map_append,
        List.map_map]
      rfl
    rw [points] at xm
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp xm
    rw [direction]
    cases face : r.forward <;> simp only [finish, face, Bool.false_eq_true, ↓reduceIte, scale] <;> omega
  have read : word (scaledPast ++ [old]) = word (past ++ [r]) := by
    simpa only [List.map_append, List.map_singleton] using order.word_reindex
  have clear : ∀ s ∈ scaledPast, old.height < s.height → ∀ x, s.left ≤ x → x ≤ s.right →
      if old.forward then x < finish ∨ old.finish < x else x < old.finish ∨ finish < x := by
    intro s sm high x lo hi
    obtain ⟨t, tm, rfl⟩ := List.mem_map.mp sm
    have disjoint := separate t tm high
    have left (u : Run) : (u.reindex scale id).left = scale u.left := by
      simp only [Run.reindex, Run.left, Nat.min_def]
      have scaleLe : scale u.start ≤ scale u.finish ↔ u.start ≤ u.finish := by dsimp [scale]; omega
      by_cases h : u.start ≤ u.finish <;> simp [scaleLe,h]
    have right (u : Run) : (u.reindex scale id).right = scale u.right := by
      simp only [Run.reindex, Run.right, Nat.max_def]
      have scaleLe : scale u.start ≤ scale u.finish ↔ u.start ≤ u.finish := by dsimp [scale]; omega
      by_cases h : u.start ≤ u.finish <;> simp [scaleLe,h]
    rw [left] at lo
    rw [right] at hi
    change scale t.left ≤ x at lo
    change x ≤ scale t.right at hi
    rw [direction]
    change if r.forward then x < finish ∨ scale r.finish < x else x < scale r.finish ∨ finish < x
    cases head : r.forward <;> simp only [finish, head, Bool.false_eq_true, ↓reduceIte, scale] at lo hi ⊢
    all_goals
      rcases disjoint with before | after
      · have fromMark := before.trans_le (min_le_left _ _)
        have fromEnd := before.trans_le (min_le_right _ _)
        omega
      · have pastMark := (le_max_left _ _).trans_lt after
        have pastEnd := (le_max_right _ _).trans_lt after
        omega
  have ⟨valid, words⟩ := check_clip_before_exposed_final_ray scaledCheck scaledMarks before near clear
  exact ⟨valid, read.symm.trans words⟩

/-- Double the abscissas so that the terminal gap can be clipped one
unit before its final ray, with no other point in the removed sliver. -/
theorem check_clip_scaled_highest_final_ray
    {past : List Run} {r : Run} {keep : List Mark} {m : Mark}
    (checked : check (past ++ [r]) = true)
    (highest : ∀ s ∈ past, s.height ≤ r.height)
    (marks : r.marks = keep ++ [m]) :
    let scale := fun x : Nat => 2 * x + 2
    let old := r.reindex scale id
    let finish := if r.forward then scale m.1 - 1 else scale m.1 + 1
    let clipped : Run := {old with finish := finish, marks := keep.map fun k => (scale k.1,k.2)}
    let shortened := past.map (Run.reindex scale id) ++ [clipped]
    check shortened = true ∧ word (past ++ [r]) = word shortened ++
      [if m.2 = .north then Junction.north else Junction.south] :=
  check_clip_scaled_of_upper_separation checked (fun s sm high => (high.not_ge (highest s sm)).elim) marks

/-- The clipped diagram retains the traversal data of every surviving
gap, up to scaling and shortening the last retained gap by one unit. -/
theorem scaled_final_ray_clip_data
    (past : List Run) (r : Run) (keep : List Mark) (m : Mark)
    (marks : r.marks = keep ++ [m]) :
    let scale := fun x : Nat => 2 * x + 2
    let old := r.reindex scale id
    let finish := if r.forward then scale m.1 - 1 else scale m.1 + 1
    let clipped : Run := {old with finish := finish, marks := keep.map fun k => (scale k.1,k.2)}
    let shortened := past.map (Run.reindex scale id) ++ [clipped]
    let data := fun runs => (Segment.all runs).map fun s => (s.run.height,s.traversalEndpoints)
    let double := fun (p : Nat × Nat × Nat) => (p.1, scale p.2.1, scale p.2.2)
    ∃ shared a,
      data (past ++ [r]) = shared ++ [(r.height,a,m.1),(r.height,m.1,r.finish)] ∧
      data shortened = shared.map double ++ [(r.height,scale a,finish)] := by
  dsimp only
  let scale := fun x : Nat => 2 * x + 2
  let finish := if r.forward then scale m.1 - 1 else scale m.1 + 1
  let clipped : Run := {r.reindex scale id with
    finish := finish, marks := keep.map fun k => (scale k.1,k.2)}
  let pts := r.start :: keep.map Prod.fst
  let a := pts.getLast (by simp [pts])
  let data := fun runs : List Run => runs.flatMap (fun r => (r.points.zip r.points.tail).map (r.height, ·))
  let double := fun (p : Nat × Nat × Nat) => (p.1, scale p.2.1, scale p.2.2)
  simp only [Segment.all_traversalData]
  change ∃ shared a,
    data (past ++ [r]) = shared ++ [(r.height,a,m.1),(r.height,m.1,r.finish)] ∧
    data (past.map (Run.reindex scale id) ++ [clipped]) = shared.map double ++ [(r.height,scale a,finish)]
  have mapPoints (s : Run) : (s.reindex scale id).points = s.points.map scale := by
    simp only [Run.reindex, Run.points, List.map_cons, List.map_append, List.map_map]
    rfl
  have zipMap (xs : List Nat) :
      (xs.map scale).zip (xs.map scale).tail =
        (xs.zip xs.tail).map (Prod.map scale scale) := by
    rw [← List.map_tail, List.zip_map]
  have scaledData : data (past.map (Run.reindex scale id)) = (data past).map double := by
    unfold data
    rw [List.flatMap_map, List.map_flatMap]
    congr 1
    funext s
    simp only [mapPoints, zipMap, List.map_map]
    rfl
  have oldPoints : r.points = pts ++ [m.1,r.finish] := by
    simp [Run.points, marks, pts, List.append_assoc]
  have newPoints : clipped.points = pts.map scale ++ [finish] := by
    simp only [clipped, pts, Run.points, Run.reindex, List.map_cons, List.map_map]
    rfl
  have last : pts.getLast? = some a := List.getLast?_eq_some_getLast (by simp [pts])
  have lastScaled : (pts.map scale).getLast? = some (scale a) := by
    simp [List.getLast?_map, last]
  refine ⟨data past ++ (pts.zip pts.tail).map (r.height, ·), a, ?_, ?_⟩
  · simp only [data, List.flatMap_append, List.flatMap_singleton, oldPoints,
      show [m.1,r.finish] = [m.1] ++ [r.finish] from rfl, ← List.append_assoc]
    rw [zip_tail_snoc, zip_tail_snoc]
    simp [last, List.getLast?_append, List.append_assoc]
  · have splitData : data (past.map (Run.reindex scale id) ++ [clipped]) =
        data (past.map (Run.reindex scale id)) ++
          (clipped.points.zip clipped.points.tail).map (clipped.height, ·) := by
      simp [data]
    rw [splitData]
    change data (past.map (Run.reindex scale id)) ++
      (clipped.points.zip clipped.points.tail).map (clipped.height, ·) = _
    rw [scaledData, newPoints, zip_tail_snoc, zipMap]
    simp only [clipped, Run.reindex, id_eq, lastScaled, Option.toList_some,
      List.map_append, List.map_singleton, List.map_map, List.append_assoc]
    rfl

private theorem segment_data_at {runs : List Run} (checked : check runs = true)
    (p : Fin ((word runs).length + 1)) :
    ((Segment.all runs).map (fun s => (s.run.height,s.traversalEndpoints)))[p.val]? =
      some ((Segment.ofColumn checked p).run.height, (Segment.ofColumn checked p).traversalEndpoints) := by
  have nonempty : runs ≠ [] := by
    intro h
    subst runs
    simp [check, simpleCenterline] at checked
  have bound : p.val < (Segment.all runs).length := by
    simpa only [Segment.all_length nonempty] using p.isLt
  rw [List.getElem?_map, List.getElem?_eq_getElem bound]
  rfl

private theorem last_column_data {past : List Run} {r : Run} {keep : List Mark} {m : Mark}
    (checked : check (past ++ [r]) = true) (marks : r.marks = keep ++ [m]) :
    let s := Segment.ofColumn checked (Fin.last (word (past ++ [r])).length)
    s.run = r ∧ s.left = min m.1 r.finish ∧ s.right = max m.1 r.finish := by
  let last := Fin.last (word (past ++ [r])).length
  let s := Segment.ofColumn checked last
  obtain ⟨shared, a, oldData, _⟩ := scaled_final_ray_clip_data past r keep m marks
  change (Segment.all (past ++ [r])).map (fun s => (s.run.height, s.traversalEndpoints)) = _ at oldData
  have len := congrArg List.length oldData
  simp only [List.length_map, Segment.all_length (show past ++ [r] ≠ [] by simp),
    List.length_append, List.length_cons, List.length_nil] at len
  have lastIndex : last.val = shared.length + 1 := by
    change (word (past ++ [r])).length = shared.length + 1
    omega
  have item := segment_data_at checked last
  rw [oldData, List.getElem?_append_right (by omega)] at item
  have diff : last.val - shared.length = 1 := by omega
  rw [diff] at item
  have data : (r.height,m.1,r.finish) = (s.run.height,s.traversalEndpoints) := Option.some.inj item
  have run := List.inj_on_of_nodup_map (heights_nodup_of_check checked) s.runMem
    (List.mem_append_right _ (by simp)) (congrArg Prod.fst data).symm
  have ends : (m.1,r.finish) = s.traversalEndpoints := congrArg Prod.snd data
  have width := s.nonempty checked
  change s.run = r ∧ s.left = min m.1 r.finish ∧ s.right = max m.1 r.finish
  refine ⟨run, ?_⟩
  cases dir : s.run.forward
  · simp only [Segment.traversalEndpoints, dir, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at ends
    rw [ends.1, ends.2, min_eq_right width.le, max_eq_left width.le]
    exact ⟨rfl,rfl⟩
  · simp only [Segment.traversalEndpoints, dir, ↓reduceIte, Prod.mk.injEq] at ends
    rw [ends.1, ends.2, min_eq_left width.le, max_eq_right width.le]
    exact ⟨rfl,rfl⟩

private theorem start_mem_stationAbscissas_prefix {past : List Run} {r s : Run}
    (checked : check (past ++ [r]) = true) (mem : s ∈ past) : s.start ∈ stationAbscissas past := by
  obtain ⟨pre, after, shape⟩ := List.append_of_mem mem
  cases pre with
  | nil => simp [shape, stationAbscissas]
  | cons h tl =>
    let prior := (h :: tl).getLast (by simp)
    have split : h :: tl = (h :: tl).dropLast ++ [prior] := (List.dropLast_append_getLast (by simp)).symm
    have edge : (prior,s) ∈ (past ++ [r]).zip (past ++ [r]).tail :=
      (adjacent_iff (past ++ [r]) prior s).mpr
        ⟨(h :: tl).dropLast, after ++ [r], by rw [shape, split]; simp [List.append_assoc]⟩
    have atStart : prior.finish = s.start :=
      beq_iff_eq.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (joins_of_check checked edge)).1).1
    rw [← atStart, stationAbscissas]
    apply List.mem_append_right
    apply List.mem_map_of_mem
    rw [shape]
    exact List.mem_append_left _ (List.getLast_mem _)

/-- The final station differs from every station on an earlier run,
so nonstrict extreme-endpoint bounds are strict in a checked drawing. -/
theorem extreme_finish_strict_of_check {past : List Run} {r : Run}
    (checked : check (past ++ [r]) = true)
    (extreme : ∀ s ∈ past, if r.forward then s.right ≤ r.finish else r.finish ≤ s.left) :
    ∀ s ∈ past, if r.forward then s.right < r.finish else r.finish < s.left := by
  intro s sm
  have distinct := (RunConnections.of_check checked).stations
  rw [stationAbscissas_snoc, List.nodup_append] at distinct
  have earlier : earlierStations past r = stationAbscissas past := by
    cases past with
    | nil => simp at sm
    | cons h t => rfl
  have ne x (mem : x ∈ stationAbscissas past) : x ≠ r.finish :=
    distinct.2.2 x (earlier.symm ▸ mem) r.finish (by simp)
  have start := ne s.start (start_mem_stationAbscissas_prefix checked sm)
  have finish := ne s.finish (List.mem_append_right _ (List.mem_map_of_mem sm))
  have bound := extreme s sm
  cases dir : r.forward
  · simp only [dir, Bool.false_eq_true, ↓reduceIte] at bound ⊢
    apply lt_of_le_of_ne bound
    rcases min_choice s.start s.finish with lo | lo
    · simpa only [Run.left,lo] using start.symm
    · simpa only [Run.left,lo] using finish.symm
  · simp only [dir, ↓reduceIte] at bound ⊢
    apply lt_of_le_of_ne bound
    rcases max_choice s.start s.finish with hi | hi
    · simpa only [Run.right,hi] using start
    · simpa only [Run.right,hi] using finish

/-- A highest unmarked west run spanning the whole drawing is
equivalent to an extreme endpoint before that west turn. -/
theorem exists_check_spanning_west_finish_iff (w : List Junction) :
    (∃ (pre : List Run) (cap : Run), check (pre ++ [cap]) = true ∧
      word (pre ++ [cap]) = w ++ [.west] ∧ cap.marks = [] ∧
      ∀ s ∈ pre, s.height < cap.height ∧ cap.left ≤ s.left ∧ s.right ≤ cap.right) ↔
    (∃ (past : List Run) (r : Run), check (past ++ [r]) = true ∧
      word (past ++ [r]) = w ∧
      ∀ s ∈ past, if r.forward then s.right < r.finish else r.finish < s.left) := by
  constructor
  · rintro ⟨pre,cap,checked,read,unmarked,spans⟩
    have nonempty : pre ≠ [] := by
      rintro rfl
      simp [word,unmarked] at read
    obtain ⟨past,r,rfl⟩ : ∃ past r, pre = past ++ [r] :=
      ⟨pre.dropLast,pre.getLast nonempty,(List.dropLast_append_getLast nonempty).symm⟩
    have height := (spans r (by simp)).1
    have base : check (past ++ [r]) = true := by
      apply check_prefix_of_no_lower_overlap checked (by simp)
      intro s sm t tm low
      obtain rfl := List.mem_singleton.mp tm
      exact ((spans s sm).1.not_gt low).elim
    have short : word (past ++ [r]) = w := by
      rw [word_snoc_unmarked past r cap unmarked, ite_eq_right height.not_gt] at read
      exact List.append_cancel_right read
    have bound : (r,cap) ∈ ((past ++ [r]) ++ [cap]).zip ((past ++ [r]) ++ [cap]).tail :=
      (adjacent_iff _ _ _).mpr ⟨past,[],by simp [List.append_assoc]⟩
    have joined := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (joins_of_check checked bound)).1
    have meet : r.finish = cap.start := beq_iff_eq.mp joined.1
    have turn : r.forward ≠ cap.forward := by simpa using joined.2
    have weak (s : Run) (mem : s ∈ past) :
        if r.forward then s.right ≤ r.finish else r.finish ≤ s.left := by
      obtain ⟨_,lo,hi⟩ := spans s (List.mem_append_left _ mem)
      cases dir : r.forward
      · have capDir : cap.forward = true := by cases c : cap.forward <;> simp_all
        have edge : cap.left = r.finish := (min_eq_left (of_decide_eq_true capDir).le).trans meet.symm
        simpa only [edge,dir,Bool.false_eq_true,↓reduceIte] using lo
      · have capDir : cap.forward = false := by cases c : cap.forward <;> simp_all
        have edge : cap.right = r.finish :=
          (max_eq_left (Nat.le_of_not_gt (of_decide_eq_false capDir))).trans meet.symm
        simpa only [edge,dir,↓reduceIte] using hi
    exact ⟨past,r,base,short,extreme_finish_strict_of_check base weak⟩
  · rintro ⟨past,r,checked,read,extreme⟩
    obtain ⟨before,cap,valid,reads,marks,spans⟩ := check_append_spanning_west_of_extreme_finish checked extreme
    exact ⟨before,cap,valid,reads.trans (congrArg (· ++ [.west]) read),marks,spans⟩

private theorem strict_separation_of_top_last_column {past : List Run} {r : Run} {keep : List Mark} {m : Mark}
    (checked : check (past ++ [r]) = true) (marks : r.marks = keep ++ [m])
    (maximal : (Segment.ofColumn checked (Fin.last (word (past ++ [r])).length)).IsTop) :
    ∀ s ∈ past, r.height < s.height → s.right < min m.1 r.finish ∨ max m.1 r.finish < s.left := by
  let last := Segment.ofColumn checked (Fin.last (word (past ++ [r])).length)
  obtain ⟨atRun,left,right⟩ := last_column_data checked marks
  change last.run = r at atRun
  change last.left = min m.1 r.finish at left
  change last.right = max m.1 r.finish at right
  intro s sm lower
  have levels : last.height < s.height := by simpa only [Segment.height,atRun] using lower
  have noOverlap : ¬ (s.left < last.right ∧ last.left < s.right) := by
    intro ov
    have sValid := List.all_eq_true.mp (ordered_of_check checked) s (List.mem_append_left _ sm)
    have sWidth : s.left < s.right := by
      have diff := s.start_ne_finish sValid
      rcases min_choice s.start s.finish with lo | lo <;>
        rcases max_choice s.start s.finish with hi | hi <;>
        simp only [Run.left,Run.right,lo,hi] <;>
        have loBound := min_le_left s.start s.finish <;>
        have hiBound := le_max_left s.start s.finish <;>
        have loBound' := min_le_right s.start s.finish <;>
        have hiBound' := le_max_right s.start s.finish <;> omega
    let x := max last.left s.left
    obtain ⟨a,b,gap,lo,hi⟩ := s.segment_covering_unit (x := x) (le_max_right _ _)
      (max_lt ov.2 sWidth)
    let high : Segment (past ++ [r]) := ⟨s,a,b,List.mem_append_left _ sm,gap⟩
    have within : last.Within high := Segment.Within.of_overlap levels.le
      ⟨(le_max_left _ _).trans_lt hi, lo.trans_lt (max_lt (last.nonempty checked) ov.1)⟩
    exact levels.ne (congrArg Segment.height (maximal high within))
  have earlier : earlierStations past r = stationAbscissas past := by
    cases past with
    | nil => simp at sm
    | cons h t => rfl
  have oldSide (x : Nat) (station : x ∈ stationAbscissas past) : x ≠ m.1 ∧ x ≠ r.finish := by
    have early : x ∈ earlierStations past r := earlier.symm ▸ station
    have clear := RunConnections.of_check checked
    have mark : m ∈ r.marks := by simp [marks]
    refine ⟨?_, ?_⟩
    · intro same
      apply clear.marks r (List.mem_append_right _ (by simp)) m mark
      rw [stationAbscissas_snoc]
      exact List.mem_append_left _ (same ▸ early)
    · have distinct := clear.stations
      rw [stationAbscissas_snoc, List.nodup_append] at distinct
      exact distinct.2.2 x early r.finish (by simp)
  have start := oldSide s.start (start_mem_stationAbscissas_prefix checked sm)
  have finish := oldSide s.finish (List.mem_append_right _ (List.mem_map_of_mem sm))
  have minAway : s.right ≠ min m.1 r.finish := by
    rcases max_choice s.start s.finish with endS | endS <;>
      rcases min_choice m.1 r.finish with beginR | beginR <;>
      simp only [Run.right, endS, beginR] <;> first | exact start.1 | exact start.2 | exact finish.1 | exact finish.2
  have maxAway : max m.1 r.finish ≠ s.left := by
    rcases min_choice s.start s.finish with beginS | beginS <;>
      rcases max_choice m.1 r.finish with endR | endR <;>
      simp only [Run.left, beginS, endR] <;>
      first | exact Ne.symm start.1 | exact Ne.symm start.2 | exact Ne.symm finish.1 | exact Ne.symm finish.2
  rcases not_and_or.mp noOverlap with before | after
  · exact Or.inr (lt_of_le_of_ne (right ▸ Nat.le_of_not_gt before) maxAway)
  · exact Or.inl (lt_of_le_of_ne (left ▸ Nat.le_of_not_gt after) minAway)

/-- A highest gap in the final run's component can be clipped
even if other components contain higher runs. -/
theorem check_clip_scaled_maximal_final_ray
    {past : List Run} {r : Run} {keep : List Mark} {m : Mark}
    (checked : check (past ++ [r]) = true)
    (marks : r.marks = keep ++ [m])
    (maximal : (Segment.ofColumn checked (Fin.last (word (past ++ [r])).length)).IsTop) :
    let scale := fun x : Nat => 2 * x + 2
    let old := r.reindex scale id
    let finish := if r.forward then scale m.1 - 1 else scale m.1 + 1
    let clipped : Run := {old with finish := finish, marks := keep.map fun k => (scale k.1,k.2)}
    let shortened := past.map (Run.reindex scale id) ++ [clipped]
    check shortened = true ∧ word (past ++ [r]) = word shortened ++
      [if m.2 = .north then Junction.north else Junction.south] :=
  check_clip_scaled_of_upper_separation checked (strict_separation_of_top_last_column checked marks maximal) marks

private theorem last_column_top_of_highest_run {past : List Run} {r : Run} {keep : List Mark} {m : Mark}
    (checked : check (past ++ [r]) = true) (highest : ∀ s ∈ past, s.height ≤ r.height)
    (marks : r.marks = keep ++ [m]) :
    (Segment.ofColumn checked (Fin.last (word (past ++ [r])).length)).IsTop := by
  let root := Segment.ofColumn checked (Fin.last (word (past ++ [r])).length)
  have atRun : root.run = r := (last_column_data checked marks).1
  intro s within
  have le : s.height ≤ r.height := by
    rcases List.mem_append.mp s.runMem with prior | last
    · exact highest _ prior
    · exact le_of_eq (congrArg Run.height (List.mem_singleton.mp last))
  exact within.eq_of_height_eq checked
    (le_antisymm within.height_le (show s.height ≤ root.height by simpa only [Segment.height, atRun] using le))


/-- On every retained gap the height and first endpoint are preserved.
Only the end of the last retained gap moves inside the doubled gap. -/
theorem scaled_final_ray_clip_columns
    {past : List Run} {r : Run} {keep : List Mark} {m : Mark}
    (marks : r.marks = keep ++ [m]) (checked : check (past ++ [r]) = true) :
    let scale := fun x : Nat => 2 * x + 2
    let old := r.reindex scale id
    let finish := if r.forward then scale m.1 - 1 else scale m.1 + 1
    let clipped : Run := {old with finish := finish, marks := keep.map fun k => (scale k.1,k.2)}
    let shortened := past.map (Run.reindex scale id) ++ [clipped]
    ∀ (valid : check shortened = true)
      (p : Fin ((word shortened).length + 1)) (q : Fin ((word (past ++ [r])).length + 1)), p.val = q.val →
      let a := Segment.ofColumn checked q
      let b := Segment.ofColumn valid p
      b.height = a.height ∧ b.traversalEndpoints.1 = scale a.traversalEndpoints.1 ∧
        (b.traversalEndpoints.2 = scale a.traversalEndpoints.2 ∨
          p.val = (word shortened).length ∧ a.run.height = r.height ∧
            a.traversalEndpoints.2 = m.1 ∧ b.traversalEndpoints.2 = finish) := by
  dsimp only
  let scale := fun x : Nat => 2 * x + 2
  let finish := if r.forward then scale m.1 - 1 else scale m.1 + 1
  let clipped : Run := {r.reindex scale id with
    finish := finish, marks := keep.map fun k => (scale k.1,k.2)}
  let shortened := past.map (Run.reindex scale id) ++ [clipped]
  intro valid p q same
  let a := Segment.ofColumn checked q
  let b := Segment.ofColumn valid p
  let shortData := (Segment.all shortened).map fun s => (s.run.height,s.traversalEndpoints)
  let oldData := (Segment.all (past ++ [r])).map fun s => (s.run.height,s.traversalEndpoints)
  let double := fun (p : Nat × Nat × Nat) => (p.1, scale p.2.1, scale p.2.2)
  obtain ⟨shared, x, before, after⟩ := scaled_final_ray_clip_data past r keep m marks
  change oldData = shared ++ [(r.height,x,m.1),(r.height,m.1,r.finish)] at before
  change shortData = shared.map double ++ [(r.height,scale x,finish)] at after
  have shorter : (word shortened).length = shared.length := by
    have len := congrArg List.length after
    have ne : shortened ≠ [] := by simp [shortened]
    simp only [shortData, List.length_map, Segment.all_length ne, List.length_append,
      List.length_singleton] at len
    omega
  have oldAt : oldData[q.val]? = some (a.run.height,a.traversalEndpoints) := segment_data_at checked q
  have newAt : shortData[p.val]? = some (b.run.height,b.traversalEndpoints) := segment_data_at valid p
  rw [← same, before] at oldAt
  rw [after] at newAt
  by_cases interior : p.val < shared.length
  · rw [List.getElem?_append_left interior] at oldAt
    rw [List.getElem?_append_left (by simpa only [List.length_map] using interior), List.getElem?_map, oldAt] at newAt
    have sameData := Option.some.inj newAt
    exact ⟨(congrArg Prod.fst sameData).symm,
      (congrArg (fun s : Nat × Nat × Nat => s.2.1) sameData).symm,
      Or.inl (congrArg (fun s : Nat × Nat × Nat => s.2.2) sameData).symm⟩
  · have last : p.val = shared.length := by
      have bound : p.val < (word shortened).length + 1 := p.isLt
      omega
    rw [List.getElem?_append_right (by omega)] at oldAt
    rw [List.getElem?_append_right (by simp only [List.length_map, last]; exact le_rfl)] at newAt
    simp only [last, List.length_map, Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq,
      Prod.mk.injEq] at oldAt newAt
    exact ⟨newAt.1.symm.trans oldAt.1, (congrArg Prod.fst newAt.2).symm.trans
      (congrArg (scale ∘ Prod.fst) oldAt.2),
      Or.inr ⟨last.trans shorter.symm, oldAt.1.symm, (congrArg Prod.snd oldAt.2).symm,
        (congrArg Prod.snd newAt.2).symm⟩⟩

/-- Any two surviving gaps overlap after clipping exactly when they
overlapped before, and retain their original relative heights. -/
theorem scaled_final_ray_clip_overlaps
    {past : List Run} {r : Run} {keep : List Mark} {m : Mark}
    (marks : r.marks = keep ++ [m]) (checked : check (past ++ [r]) = true) :
    let scale := fun x : Nat => 2 * x + 2
    let old := r.reindex scale id
    let finish := if r.forward then scale m.1 - 1 else scale m.1 + 1
    let clipped : Run := {old with finish := finish, marks := keep.map fun k => (scale k.1,k.2)}
    let shortened := past.map (Run.reindex scale id) ++ [clipped]
    ∀ (valid : check shortened = true)
      (p q : Fin ((word shortened).length + 1)) (a b : Fin ((word (past ++ [r])).length + 1)),
      p.val = a.val → q.val = b.val →
      (Segment.ofColumn valid p).height = (Segment.ofColumn checked a).height ∧
      ((Segment.ofColumn valid p).Overlaps (Segment.ofColumn valid q) ↔
        (Segment.ofColumn checked a).Overlaps (Segment.ofColumn checked b)) := by
  dsimp only
  intro valid p q a b pa qb
  have bounds (p : Fin _) (a : Fin _) (pa : p.val = a.val) :
      let short := Segment.ofColumn valid p
      let full := Segment.ofColumn checked a
      if r.forward then
        short.left = 2 * full.left + 2 ∧
          2 * full.right + 1 ≤ short.right ∧ short.right ≤ 2 * full.right + 2
      else
        short.right = 2 * full.right + 2 ∧
          2 * full.left + 2 ≤ short.left ∧ short.left ≤ 2 * full.left + 3 := by
    let short := Segment.ofColumn valid p
    let full := Segment.ofColumn checked a
    have sw := short.nonempty valid
    have fw := full.nonempty checked
    obtain ⟨_, start, same | ⟨_, height, far, moved⟩⟩ :=
      scaled_final_ray_clip_columns marks checked valid p a pa
    · change short.traversalEndpoints.1 = 2 * full.traversalEndpoints.1 + 2 at start
      change short.traversalEndpoints.2 = 2 * full.traversalEndpoints.2 + 2 at same
      cases sd : short.run.forward <;> cases fd : full.run.forward <;>
        by_cases rd : r.forward = true <;>
        simp only [Segment.traversalEndpoints, sd, fd, rd, Bool.false_eq_true, ↓reduceIte] at start same ⊢ <;>
        dsimp only [short, full] at sw fw start same <;> omega
    · have sameRun : full.run = r := List.inj_on_of_nodup_map (heights_nodup_of_check checked)
        full.runMem (List.mem_append_right _ (by simp)) height
      have heading : full.run.forward = r.forward := congrArg Run.forward sameRun
      change short.traversalEndpoints.1 = 2 * full.traversalEndpoints.1 + 2 at start
      change full.traversalEndpoints.2 = m.1 at far
      change short.traversalEndpoints.2 =
        (if r.forward then 2 * m.1 + 2 - 1 else 2 * m.1 + 2 + 1) at moved
      cases sd : short.run.forward <;> by_cases rd : r.forward = true <;>
        simp only [Segment.traversalEndpoints, sd, heading, rd, Bool.false_eq_true, ↓reduceIte]
          at start far moved ⊢ <;>
        dsimp only [short, full] at sw fw start far moved <;> omega
  refine ⟨(scaled_final_ray_clip_columns marks checked valid p a pa).1, ?_⟩
  have left := bounds p a pa
  have right := bounds q b qb
  by_cases rd : r.forward = true <;>
    simp only [rd, Bool.false_eq_true, ↓reduceIte, Segment.Overlaps] at left right ⊢ <;> omega

private theorem exists_column_of_segment {runs : List Run} (checked : check runs = true)
    (s : Segment runs) : ∃ p, Segment.ofColumn checked p = s := by
  have nonempty : runs ≠ [] := List.ne_nil_of_mem s.runMem
  obtain ⟨p, eq⟩ := List.mem_iff_get.mp (Segment.mem_all s)
  exact ⟨Fin.cast (Segment.all_length nonempty) p, eq⟩

/-- Deleting the last ray removes exactly its outgoing gap. The map
from retained gaps back to the original diagram preserves each height,
overlap edge, and traversal index. -/
theorem exists_scaled_final_ray_clip_embedding_of_top_with_endpoints
    {past : List Run} {r : Run} {keep : List Mark} {m : Mark}
    (checked : check (past ++ [r]) = true)
    (marks : r.marks = keep ++ [m])
    (maximal : (Segment.ofColumn checked (Fin.last (word (past ++ [r])).length)).IsTop) :
    ∃ (shortened : List Run) (valid : check shortened = true)
      (embed : Segment shortened ↪ Segment (past ++ [r])) (deleted : Segment (past ++ [r])),
      word (past ++ [r]) = word shortened ++ [if m.2 = .north then Junction.north else .south] ∧
      (∀ a, (embed a).height = a.height) ∧
      (∀ a b, (embed a).Overlaps (embed b) ↔ a.Overlaps b) ∧
      (∀ s, s ∈ Set.range embed ↔ s ≠ deleted) ∧ deleted.height = r.height ∧
      deleted = Segment.ofColumn checked (Fin.last (word (past ++ [r])).length) ∧
      (∀ (p : Fin ((word shortened).length + 1)) (q : Fin ((word (past ++ [r])).length + 1)),
        p.val = q.val → embed (Segment.ofColumn valid p) = Segment.ofColumn checked q) ∧
      ∀ s : Segment shortened, (embed s).height < deleted.height →
        s.left = 2 * (embed s).left + 2 ∧ s.right = 2 * (embed s).right + 2 := by
  classical
  let scale := fun x : Nat => 2 * x + 2
  let finish := if r.forward then scale m.1 - 1 else scale m.1 + 1
  let clipped : Run := {r.reindex scale id with finish := finish, marks := keep.map fun k => (scale k.1,k.2)}
  let shortened := past.map (Run.reindex scale id) ++ [clipped]
  have ⟨valid, read⟩ : check shortened = true ∧
      word (past ++ [r]) = word shortened ++ [if m.2 = .north then Junction.north else .south] :=
    check_clip_scaled_maximal_final_ray checked marks maximal
  have length : (word (past ++ [r])).length = (word shortened).length + 1 := by
    rw [read, List.length_append, List.length_singleton]
  let col := fun s => Classical.choose (exists_column_of_segment valid s)
  have atCol s : Segment.ofColumn valid (col s) = s :=
    Classical.choose_spec (exists_column_of_segment valid s)
  let toFull (p : Fin ((word shortened).length + 1)) : Fin ((word (past ++ [r])).length + 1) :=
    ⟨p.val, by rw [length]; exact Nat.lt_succ_of_lt p.isLt⟩
  let embed : Segment shortened ↪ Segment (past ++ [r]) :=
    ⟨fun s => Segment.ofColumn checked (toFull (col s)), fun _ _ same => by
      have eq := Fin.ext_iff.mp (Segment.ofColumn_injective checked same)
      exact (atCol _).symm.trans ((congrArg (Segment.ofColumn valid) (Fin.ext eq)).trans (atCol _))⟩
  let last := Fin.last (word (past ++ [r])).length
  let deleted := Segment.ofColumn checked last
  have gone : deleted.height = r.height := congrArg Run.height (last_column_data checked marks).1
  refine ⟨shortened, valid, embed, deleted, read, ?_, ?_, ?_, gone, rfl, ?_, ?_⟩
  · intro a
    have h := (scaled_final_ray_clip_columns marks checked valid (col a) (toFull (col a)) rfl).1
    rw [atCol] at h
    exact h.symm
  · intro a b
    have h := (scaled_final_ray_clip_overlaps marks checked valid
      (col a) (col b) (toFull (col a)) (toFull (col b)) rfl rfl).2
    rw [atCol, atCol] at h
    exact h.symm
  · intro s
    constructor
    · rintro ⟨a, rfl⟩ same
      have eq := Fin.ext_iff.mp (Segment.ofColumn_injective checked same)
      change (col a).val = (word (past ++ [r])).length at eq
      have bound : (col a).val < (word shortened).length + 1 := (col a).isLt
      omega
    · intro keep
      obtain ⟨q, rfl⟩ := exists_column_of_segment checked s
      have ne : q.val ≠ (word (past ++ [r])).length := fun same =>
        keep (congrArg (Segment.ofColumn checked) (Fin.ext same))
      let p : Fin ((word shortened).length + 1) := ⟨q.val, by have := q.isLt; omega⟩
      refine ⟨Segment.ofColumn valid p, ?_⟩
      have pick := Segment.ofColumn_injective valid (atCol (Segment.ofColumn valid p))
      exact congrArg (Segment.ofColumn checked) (Fin.ext ((Fin.ext_iff.mp pick).trans rfl))
  · intro p q same
    have pick := Segment.ofColumn_injective valid (atCol (Segment.ofColumn valid p))
    exact congrArg (Segment.ofColumn checked) (Fin.ext ((Fin.ext_iff.mp pick).trans same))
  · intro s low
    let p := col s
    let q := toFull p
    have mapped : embed s = Segment.ofColumn checked q := rfl
    have endpoints := scaled_final_ray_clip_columns marks checked valid p q rfl
    rw [atCol s, ← mapped] at endpoints
    have finish := endpoints.2.2.resolve_right (fun different =>
      low.ne (different.2.1.trans gone.symm))
    have minmax {rs : List Run} (ok : check rs = true) (s : Segment rs) :
        min s.traversalEndpoints.1 s.traversalEndpoints.2 = s.left ∧
        max s.traversalEndpoints.1 s.traversalEndpoints.2 = s.right := by
      have width := s.nonempty ok
      cases dir : s.run.forward <;>
        simp [Segment.traversalEndpoints,dir,Nat.min_eq_left width.le,Nat.min_eq_right width.le,
          Nat.max_eq_left width.le,Nat.max_eq_right width.le]
    have new := minmax valid s
    have old := minmax checked (embed s)
    rw [← new.1, ← new.2, endpoints.2.1, finish, ← old.1, ← old.2]
    simp only [Nat.min_def, Nat.max_def]
    split <;> split <;> omega

theorem exists_scaled_final_ray_clip_embedding_of_top
    {past : List Run} {r : Run} {keep : List Mark} {m : Mark}
    (checked : check (past ++ [r]) = true)
    (marks : r.marks = keep ++ [m])
    (maximal : (Segment.ofColumn checked (Fin.last (word (past ++ [r])).length)).IsTop) :
    ∃ (shortened : List Run) (valid : check shortened = true)
      (embed : Segment shortened ↪ Segment (past ++ [r])) (deleted : Segment (past ++ [r])),
      word (past ++ [r]) = word shortened ++ [if m.2 = .north then Junction.north else .south] ∧
      (∀ a, (embed a).height = a.height) ∧
      (∀ a b, (embed a).Overlaps (embed b) ↔ a.Overlaps b) ∧
      (∀ s, s ∈ Set.range embed ↔ s ≠ deleted) ∧ deleted.height = r.height ∧
      deleted = Segment.ofColumn checked (Fin.last (word (past ++ [r])).length) ∧
      ∀ (p : Fin ((word shortened).length + 1)) (q : Fin ((word (past ++ [r])).length + 1)),
        p.val = q.val → embed (Segment.ofColumn valid p) = Segment.ofColumn checked q := by
  obtain ⟨shortened,valid,embed,deleted,read,levels,overlaps,kept,gone,last,columns,_⟩ :=
    exists_scaled_final_ray_clip_embedding_of_top_with_endpoints checked marks maximal
  exact ⟨shortened,valid,embed,deleted,read,levels,overlaps,kept,gone,last,columns⟩

/-- Deleting the last ray removes exactly its outgoing gap. The map
from retained gaps back to the original diagram preserves each height,
overlap edge, and traversal index. -/
theorem exists_scaled_final_ray_clip_embedding
    {past : List Run} {r : Run} {keep : List Mark} {m : Mark}
    (checked : check (past ++ [r]) = true)
    (highest : ∀ s ∈ past, s.height ≤ r.height) (marks : r.marks = keep ++ [m]) :
    ∃ (shortened : List Run) (valid : check shortened = true)
      (embed : Segment shortened ↪ Segment (past ++ [r])) (deleted : Segment (past ++ [r])),
      word (past ++ [r]) = word shortened ++ [if m.2 = .north then Junction.north else .south] ∧
      (∀ a, (embed a).height = a.height) ∧
      (∀ a b, (embed a).Overlaps (embed b) ↔ a.Overlaps b) ∧
      (∀ s, s ∈ Set.range embed ↔ s ≠ deleted) ∧ deleted.height = r.height ∧
      ∀ (p : Fin ((word shortened).length + 1)) (q : Fin ((word (past ++ [r])).length + 1)),
        p.val = q.val → embed (Segment.ofColumn valid p) = Segment.ofColumn checked q := by
  obtain ⟨shortened, valid, embed, deleted, read, levels, overlaps, kept, gone, _, columns⟩ :=
    exists_scaled_final_ray_clip_embedding_of_top checked marks (last_column_top_of_highest_run checked highest marks)
  exact ⟨shortened, valid, embed, deleted, read, levels, overlaps, kept, gone, columns⟩

private theorem connectedBelow_clip_embedding_iff {full short : List Run}
    (embed : Segment short ↪ Segment full)
    (deleted : Segment full)
    (levels : ∀ s, (embed s).height = s.height)
    (overlaps : ∀ s t, (embed s).Overlaps (embed t) ↔ s.Overlaps t)
    (kept : ∀ s, s ∈ Set.range embed ↔ s ≠ deleted)
    (a b : Segment short) (h : Nat) (avoids : ¬ deleted.ConnectedBelow h (embed b)) :
    (embed a).ConnectedBelow h (embed b) ↔ a.ConnectedBelow h b := by
  have edges (s t : Segment short) :
      (embed s).OverlapsBelow h (embed t) ↔ s.OverlapsBelow h t := by
    simp only [Segment.OverlapsBelow, levels, overlaps]
  constructor
  · intro connected
    have reverse := connected.symm
    have lift {t : Segment full} (walk : Relation.ReflTransGen (Segment.OverlapsBelow h) (embed b) t)
        (bound : t.height ≤ h) : ∃ s, embed s = t ∧
          Relation.ReflTransGen (Segment.OverlapsBelow h) b s := by
      induction walk with
      | refl => exact ⟨b, rfl, .refl⟩
      | @tail u t walk edge ih =>
        have survives : t ≠ deleted := by
          intro gone
          exact avoids (gone ▸ (show (embed b).ConnectedBelow h t from
            ⟨reverse.1, bound, walk.tail edge⟩).symm)
        obtain ⟨s, rfl⟩ := (kept t).mpr survives
        obtain ⟨p, rfl, lifted⟩ := ih edge.1
        exact ⟨s,rfl,lifted.tail ((edges p s).mp edge)⟩
    obtain ⟨s, eq, path⟩ := lift reverse.2.2 reverse.2.1
    have same : s = a := embed.injective eq
    subst s
    exact (show b.ConnectedBelow h a from
      ⟨(levels b) ▸ reverse.1, (levels a) ▸ reverse.2.1, path⟩).symm
  · intro shortened
    exact ⟨(levels a).symm ▸ shortened.1, (levels b).symm ▸ shortened.2.1,
      Relation.ReflTransGen.lift embed (fun p q => (edges p q).mpr) a b shortened.2.2⟩

private theorem within_clip_embedding_iff {full short : List Run}
    (embed : Segment short ↪ Segment full) (deleted : Segment full)
    (levels : ∀ s, (embed s).height = s.height)
    (overlaps : ∀ s t, (embed s).Overlaps (embed t) ↔ s.Overlaps t)
    (kept : ∀ s, s ∈ Set.range embed ↔ s ≠ deleted)
    (maximal : deleted.IsTop) (a b : Segment short) :
    (embed a).Within (embed b) ↔ a.Within b := by
  unfold Segment.Within
  rw [← levels b]
  exact connectedBelow_clip_embedding_iff embed deleted levels overlaps kept a b (embed b).height
    (fun reaches => (kept (embed b)).mp ⟨b,rfl⟩ (maximal _ reaches).symm)

private theorem topComponent_clip_eq_iff_connected_below_deleted {full short : List Run}
    (checked : check full = true) (valid : check short = true)
    (embed : Segment short ↪ Segment full) (deleted : Segment full)
    (levels : ∀ s, (embed s).height = s.height)
    (overlaps : ∀ s t, (embed s).Overlaps (embed t) ↔ s.Overlaps t)
    (kept : ∀ s, s ∈ Set.range embed ↔ s ≠ deleted)
    (maximal : deleted.IsTop) {a b : Segment short} (under : (embed a).Within deleted) :
    Segment.topComponent valid a = Segment.topComponent valid b ↔
      (embed a).ConnectedBelow (deleted.height - 1) (embed b) := by
  have lower {s : Segment full} (survives : s ≠ deleted) (inside : s.Within deleted) :
      s.height < deleted.height := lt_of_le_of_ne inside.height_le
    (fun eq => survives (inside.eq_of_height_eq checked eq))
  have positive : 0 < deleted.height := Nat.zero_lt_of_lt
    (lower ((kept (embed a)).mp ⟨a,rfl⟩) under)
  constructor
  · intro same
    obtain ⟨c,ac,bc⟩ := (Segment.topComponent_eq_iff_common_container valid).mp same
    have lift (s : Segment short) (inside : s.Within c) : (embed s).Within (embed c) :=
      (within_clip_embedding_iff embed deleted levels overlaps kept maximal s c).mpr inside
    have inDeleted : (embed c).Within deleted :=
      ((lift a ac).containers_chain under).resolve_right (fun out =>
        (kept (embed c)).mp ⟨c,rfl⟩ (maximal _ out).symm)
    have height := lower ((kept (embed c)).mp ⟨c,rfl⟩) inDeleted
    exact (Segment.ConnectedBelow.trans (lift a ac) (lift b bc).symm).mono (by omega)
  · intro fullConnected
    have avoids : ¬ deleted.ConnectedBelow (deleted.height - 1) (embed b) := by
      intro impossible
      have := impossible.1
      omega
    have shortConnected := (connectedBelow_clip_embedding_iff embed deleted levels overlaps kept
      a b (deleted.height - 1) avoids).mp fullConnected
    have path := shortConnected.2.2
    clear shortConnected fullConnected avoids
    induction path with
    | refl => rfl
    | @tail p q _ edge ih =>
      apply ih.trans
      apply (Segment.topComponent_eq_iff_common_container valid).mpr
      rcases le_total p.height q.height with le | ge
      · exact ⟨q, Segment.Within.of_overlap le edge.2.2, Segment.Within.refl q⟩
      · exact ⟨p, Segment.Within.refl p, Segment.Within.of_overlap ge edge.2.2.symm⟩

/-- Every original component except the deleted terminal gap's
component survives unchanged as a component of the shorter diagram. -/
theorem exists_scaled_top_final_ray_clip_preserving_components_with_endpoints
    {past : List Run} {r : Run} {keep : List Mark} {m : Mark}
    (checked : check (past ++ [r]) = true)
    (marks : r.marks = keep ++ [m])
    (maximal : (Segment.ofColumn checked (Fin.last (word (past ++ [r])).length)).IsTop) :
    ∃ (shortened : List Run) (valid : check shortened = true)
      (embed : Segment shortened ↪ Segment (past ++ [r])) (deleted : Segment (past ++ [r])),
      word (past ++ [r]) = word shortened ++ [if m.2 = .north then Junction.north else .south] ∧
      (∀ a, (embed a).height = a.height) ∧
      (∀ a b, (embed a).Overlaps (embed b) ↔ a.Overlaps b) ∧
      (∀ s, s ∈ Set.range embed ↔ s ≠ deleted) ∧
      (∀ (p : Fin ((word shortened).length + 1)) (q : Fin ((word (past ++ [r])).length + 1)),
        p.val = q.val → embed (Segment.ofColumn valid p) = Segment.ofColumn checked q) ∧
      deleted = Segment.ofColumn checked (Fin.last (word (past ++ [r])).length) ∧
      deleted.IsTop ∧
      (∀ (a : Segment shortened) (b : Segment (past ++ [r])),
        b.IsTop → b ≠ deleted → (embed a).Within b →
        embed (Segment.topComponent valid a).val = b) ∧
      (∀ a b, (embed a).Within deleted →
        (Segment.topComponent valid a = Segment.topComponent valid b ↔
          (embed a).ConnectedBelow (deleted.height - 1) (embed b))) ∧
      ∀ s : Segment shortened, (embed s).height < deleted.height →
        s.left = 2 * (embed s).left + 2 ∧ s.right = 2 * (embed s).right + 2 := by
  obtain ⟨shortened,valid,embed,deleted,read,levels,overlaps,kept,_,atLast,columns,ends⟩ :=
    exists_scaled_final_ray_clip_embedding_of_top_with_endpoints checked marks maximal
  have topDeleted : deleted.IsTop := atLast.symm ▸ maximal
  refine ⟨shortened,valid,embed,deleted,read,levels,overlaps,kept,columns,atLast,topDeleted,?_,
    fun _ _ under => topComponent_clip_eq_iff_connected_below_deleted checked valid embed deleted
      levels overlaps kept topDeleted under, ends⟩
  intro a b top survives within
  obtain ⟨c, rfl⟩ := (kept b).mpr survives
  have preserves (s t : Segment shortened) :=
    within_clip_embedding_iff embed deleted levels overlaps kept topDeleted s t
  have cTop : c.IsTop := fun t ct => embed.injective (top _ ((preserves c t).mpr ct))
  have eq := Segment.topComponent_eq_of_within valid (b := ⟨c,cTop⟩) ((preserves a c).mp within)
  exact congrArg (fun root : Segment.TopComponent shortened => embed root.val) eq

theorem exists_scaled_top_final_ray_clip_preserving_components
    {past : List Run} {r : Run} {keep : List Mark} {m : Mark}
    (checked : check (past ++ [r]) = true)
    (marks : r.marks = keep ++ [m])
    (maximal : (Segment.ofColumn checked (Fin.last (word (past ++ [r])).length)).IsTop) :
    ∃ (shortened : List Run) (valid : check shortened = true)
      (embed : Segment shortened ↪ Segment (past ++ [r])) (deleted : Segment (past ++ [r])),
      word (past ++ [r]) = word shortened ++ [if m.2 = .north then Junction.north else .south] ∧
      (∀ a, (embed a).height = a.height) ∧
      (∀ a b, (embed a).Overlaps (embed b) ↔ a.Overlaps b) ∧
      (∀ s, s ∈ Set.range embed ↔ s ≠ deleted) ∧
      (∀ (p : Fin ((word shortened).length + 1)) (q : Fin ((word (past ++ [r])).length + 1)),
        p.val = q.val → embed (Segment.ofColumn valid p) = Segment.ofColumn checked q) ∧
      deleted = Segment.ofColumn checked (Fin.last (word (past ++ [r])).length) ∧
      deleted.IsTop ∧
      (∀ (a : Segment shortened) (b : Segment (past ++ [r])),
        b.IsTop → b ≠ deleted → (embed a).Within b →
        embed (Segment.topComponent valid a).val = b) ∧
      ∀ a b, (embed a).Within deleted →
        (Segment.topComponent valid a = Segment.topComponent valid b ↔
          (embed a).ConnectedBelow (deleted.height - 1) (embed b)) := by
  obtain ⟨shortened,valid,embed,deleted,read,levels,overlaps,kept,columns,last,top,survives,children,_⟩ :=
    exists_scaled_top_final_ray_clip_preserving_components_with_endpoints checked marks maximal
  exact ⟨shortened,valid,embed,deleted,read,levels,overlaps,kept,columns,last,top,survives,children⟩

/-- Every original component except the deleted terminal gap's
component survives unchanged as a component of the shorter diagram. -/
theorem exists_scaled_final_ray_clip_preserving_components
    {past : List Run} {r : Run} {keep : List Mark} {m : Mark}
    (checked : check (past ++ [r]) = true)
    (highest : ∀ s ∈ past, s.height ≤ r.height) (marks : r.marks = keep ++ [m]) :
    ∃ (shortened : List Run) (valid : check shortened = true)
      (embed : Segment shortened ↪ Segment (past ++ [r])) (deleted : Segment (past ++ [r])),
      word (past ++ [r]) = word shortened ++ [if m.2 = .north then Junction.north else .south] ∧
      (∀ a, (embed a).height = a.height) ∧
      (∀ a b, (embed a).Overlaps (embed b) ↔ a.Overlaps b) ∧
      (∀ s, s ∈ Set.range embed ↔ s ≠ deleted) ∧
      (∀ (p : Fin ((word shortened).length + 1)) (q : Fin ((word (past ++ [r])).length + 1)),
        p.val = q.val → embed (Segment.ofColumn valid p) = Segment.ofColumn checked q) ∧
      deleted.IsTop ∧
      ∀ (a : Segment shortened) (b : Segment (past ++ [r])),
        b.IsTop → b ≠ deleted → (embed a).Within b →
        embed (Segment.topComponent valid a).val = b := by
  obtain ⟨shortened,valid,embed,deleted,read,levels,overlaps,kept,columns,_,top,component,_⟩ :=
    exists_scaled_top_final_ray_clip_preserving_components checked marks
      (last_column_top_of_highest_run checked highest marks)
  exact ⟨shortened,valid,embed,deleted,read,levels,overlaps,kept,columns,top,component⟩

end MapFolding.RayDiagram
