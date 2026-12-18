import MapFolding.Junction
import MapFolding.PositionedStrip
import Init.Data.List.Pairwise

/-! Finite ray diagrams for the three conditions in Morgan §2.2.1.
Turns are drawn as vertical connectors between horizontal runs. Coordinates
need only encode the order of the endpoints, turns, and ray markers. -/

namespace MapFolding.RayDiagram

open RayMatching

/-- One horizontal run in the traversal of the centerline. Marks are in
traversal order, which can be from right to left. -/
structure Run where
  start : Nat
  finish : Nat
  height : Nat
  marks : List (Nat × Ray)
  deriving DecidableEq, Repr

def Run.left (r : Run) : Nat := min r.start r.finish

def Run.right (r : Run) : Nat := max r.start r.finish

def Run.forward (r : Run) : Bool := r.start < r.finish

def Run.covers (r : Run) (x : Nat) : Bool := r.left ≤ x && x ≤ r.right

def Run.points (r : Run) : List Nat := r.start :: r.marks.map Prod.fst ++ [r.finish]

def Run.wellOrdered (r : Run) : Bool :=
  let xs := r.points
  (xs.zip xs.tail).all fun (a, b) => if r.forward then a < b else b < a

def Run.segments (r : Run) : List (Nat × Nat) :=
  let xs := if r.forward then r.points else r.points.reverse
  xs.zip xs.tail

/-- Successive runs are joined at a common x-coordinate, reverse traversal
direction, and have no intervening run crossing the vertical connector. -/
def joins (runs : List Run) (a b : Run) : Bool :=
  a.finish == b.start && a.forward != b.forward &&
  runs.all fun c =>
    !(decide (min a.height b.height < c.height ∧ c.height < max a.height b.height)
      && c.covers a.finish)

/-- The starting endpoint, followed by every turn and the final endpoint. -/
def stationAbscissas (runs : List Run) : List Nat :=
  (runs.head?.map Run.start).toList ++ runs.map Run.finish

/-- The piecewise-linear centerline is a simple path. Station coordinates
are distinct so two vertical connectors never coincide. -/
def simpleCenterline (runs : List Run) : Bool :=
  let stations := stationAbscissas runs
  !runs.isEmpty && (runs.head?.map Run.forward).getD false &&
  runs.all Run.wellOrdered &&
  decide (runs.map Run.height).Nodup && decide stations.Nodup &&
  (runs.zip runs.tail).all (fun (a, b) => joins runs a b) &&
  runs.all fun r => r.marks.all fun mark => !stations.contains mark.1

/-- Every lower run reached by a north/south ray has a marker of the same kind. -/
def matchingRays (runs : List Run) : Bool :=
  runs.all fun r => r.marks.all fun mark => runs.all fun low =>
    if low.height < r.height && low.covers mark.1 then low.marks.contains mark else true

/-- A lower run covers the unit interval starting at `x`. -/
private def coversUnit (runs : List Run) (r : Run) (x : Nat) : Bool :=
  runs.any fun low => low.height < r.height && low.left ≤ x && x < low.right

/-- It suffices to test the segment's left endpoint and the right endpoints
of runs. If coverage is lost, it is first lost at a right endpoint. -/
def constrained (runs : List Run) (r : Run) (left right : Nat) : Bool :=
  (left :: runs.map Run.right).all fun x =>
    if left ≤ x && x < right then coversUnit runs r x else true

/-- Coverage only needs to be checked at the segment's left boundary
and at right endpoints of runs within the segment. -/
theorem constrained_iff_endpoints (runs : List Run) (r : Run) (left right : Nat) :
    constrained runs r left right = true ↔
      ∀ x ∈ left :: runs.map Run.right, left ≤ x → x < right →
        ∃ low ∈ runs, low.height < r.height ∧ low.left ≤ x ∧ x < low.right := by
  simp only [constrained, List.all_eq_true]
  constructor
  · intro valid x mem lo hi
    have covered : coversUnit runs r x = true := by simpa [lo, hi] using valid x mem
    simpa [coversUnit, List.any_eq_true, and_assoc] using covered
  · intro valid x mem
    by_cases lo : left ≤ x <;> by_cases hi : x < right <;> simp only [lo, hi, decide_true, decide_false,
      Bool.true_and, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    simpa [coversUnit, List.any_eq_true, and_assoc] using valid x mem lo hi

/-- The finitely many endpoint tests characterize coverage by lower runs
throughout the horizontal segment. -/
theorem constrained_iff (runs : List Run) (r : Run) (left right : Nat) :
    constrained runs r left right = true ↔
      ∀ x, left ≤ x → x < right →
        ∃ low ∈ runs, low.height < r.height ∧ low.left ≤ x ∧ x < low.right := by
  have unit (x : Nat) : coversUnit runs r x = true ↔
      ∃ low ∈ runs, low.height < r.height ∧ low.left ≤ x ∧ x < low.right := by
    simp [coversUnit, List.any_eq_true, Bool.and_eq_true, and_assoc]
  simp only [constrained, List.all_eq_true]
  constructor
  · intro checks x
    induction x with
    | zero =>
      intro hl hr
      have eq : left = 0 := by omega
      have result := checks left List.mem_cons_self
      rw [eq] at result
      exact (unit 0).mp (by simpa [hr] using result)
    | succ x ih =>
      intro hl hr
      by_cases eq : left = x + 1
      · have result := checks left List.mem_cons_self
        exact (unit (x + 1)).mp (by simpa [eq, hr] using result)
      · obtain ⟨low, hmem, hh, hlo, hhi⟩ := ih (by omega) (by omega)
        by_cases next : x + 1 < low.right
        · exact ⟨low, hmem, hh, by omega, next⟩
        · have point : low.right = x + 1 := by omega
          have result := checks low.right (List.mem_cons_of_mem _ (List.mem_map_of_mem hmem))
          exact (unit (x + 1)).mp (by simpa [point, hl, hr] using result)
  · intro covers x _
    by_cases h : left ≤ x ∧ x < right
    · have checked := (unit x).mpr (covers x h.1 h.2)
      simp [h.1, h.2, checked]
    · simp [h]

/-- The marked point on the lower run sees this upper run first. -/
def visible (runs : List Run) (lower upper : Run) (x : Nat) : Bool :=
  lower.height < upper.height && upper.covers x &&
    !runs.any (fun between => lower.height < between.height &&
      between.height < upper.height && between.covers x)

/-- Count the net turn of the visible markers interior to a segment. -/
def visibleBalance (runs : List Run) (r : Run) (left right : Nat) : Int :=
  (runs.map fun low =>
    balanceWhere (fun (x, _) => left < x && x < right && visible runs low r x) low.marks).sum

def balancedSegments (runs : List Run) : Bool :=
  runs.all fun r => r.segments.all fun (left, right) =>
    !constrained runs r left right || visibleBalance runs r left right == 0

/-- Morgan's three ray-diagram conditions. -/
def check (runs : List Run) : Bool :=
  simpleCenterline runs && matchingRays runs && balancedSegments runs

/-- Read the compass word, inserting E for a downward connector and W for
an upward connector. A north/south mark retains its label in either direction. -/
def word : List Run → List Junction
  | [] => []
  | r :: rest =>
    r.marks.map (fun (_, mark) => if mark = .north then .north else .south) ++
      (match rest with
      | [] => []
      | next :: _ => [if r.height > next.height then .east else .west]) ++ word rest


/-- A ray that reaches a lower run meets a marker of its own kind. -/
theorem match_of_matchingRays {runs : List Run} (matched : matchingRays runs = true)
    {top bottom : Run} (ht : top ∈ runs) (hb : bottom ∈ runs)
    {mark : Nat × Ray} (hm : mark ∈ top.marks) (height : bottom.height < top.height)
    (covered : bottom.covers mark.1 = true) : mark ∈ bottom.marks := by
  unfold matchingRays at matched
  have ray := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp matched top ht) mark hm)
    bottom hb
  simpa [height, covered] using ray

theorem match_of_check {runs : List Run} (h : check runs = true)
    {top bottom : Run} (ht : top ∈ runs) (hb : bottom ∈ runs)
    {mark : Nat × Ray} (hm : mark ∈ top.marks) (height : bottom.height < top.height)
    (covered : bottom.covers mark.1 = true) : mark ∈ bottom.marks :=
  match_of_matchingRays (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).2 ht hb hm height covered

theorem ordered_of_check {runs : List Run} (h : check runs = true) :
    runs.all Run.wellOrdered = true := by
  have center := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).1
  unfold simpleCenterline at center
  simp only [Bool.and_eq_true] at center
  exact center.1.1.1.1.2

theorem heights_nodup_of_check {runs : List Run} (h : check runs = true) :
    (runs.map Run.height).Nodup := by
  have center := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).1
  unfold simpleCenterline at center
  simp only [Bool.and_eq_true, decide_eq_true_eq] at center
  exact center.1.1.1.2

theorem joins_of_check {runs : List Run} (h : check runs = true) {a b : Run}
    (mem : (a, b) ∈ runs.zip runs.tail) : joins runs a b = true := by
  have center := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).1
  simp only [simpleCenterline, Bool.and_eq_true] at center
  exact List.all_eq_true.mp center.1.2 (a, b) mem

/-- A valid diagram has zero visible imbalance on a covered segment. -/
theorem balance_of_balancedSegments {runs : List Run} (balance : balancedSegments runs = true)
    {r : Run} (hr : r ∈ runs) {left right : Nat} (hs : (left, right) ∈ r.segments)
    (hc : constrained runs r left right = true) : visibleBalance runs r left right = 0 := by
  unfold balancedSegments at balance
  have tested := List.all_eq_true.mp (List.all_eq_true.mp balance r hr) (left, right) hs
  simpa [hc] using tested

theorem balance_of_check {runs : List Run} (h : check runs = true)
    {r : Run} (hr : r ∈ runs) {left right : Nat} (hs : (left, right) ∈ r.segments)
    (hc : constrained runs r left right = true) : visibleBalance runs r left right = 0 :=
  balance_of_balancedSegments (Bool.and_eq_true_iff.mp h).2 hr hs hc

private theorem pairwise_of_adjacent {α : Type} {lt : α → α → Prop}
    (trans : ∀ a b c, lt a b → lt b c → lt a c) :
    ∀ xs : List α, (∀ p ∈ xs.zip xs.tail, lt p.1 p.2) → xs.Pairwise lt
  | [], _ => .nil
  | [a], _ => .cons (by simp) .nil
  | a :: b :: xs, adj => by
    have ab : lt a b := adj (a, b) List.mem_cons_self
    have tail := pairwise_of_adjacent trans (b :: xs)
      (fun p hp => adj p (List.mem_cons_of_mem (a, b) hp))
    exact .cons (fun c hc => (List.mem_cons.mp hc).elim (fun eq => eq ▸ ab)
      (fun hm => trans _ _ _ ab ((List.pairwise_cons.mp tail).1 c hm))) tail

/-- Markers of a run in increasing x order. -/
def Run.marksLeftToRight (r : Run) : List (Nat × Ray) :=
  if r.forward then r.marks else r.marks.reverse

theorem Run.marks_increasing (r : Run) (h : r.wellOrdered = true) :
    r.marksLeftToRight.Pairwise (fun a b => a.1 < b.1) := by
  have step := List.all_eq_true.mp h
  cases forward : r.forward
  · have sorted : r.points.Pairwise (fun a b => b < a) :=
      pairwise_of_adjacent (lt := fun a b : Nat => b < a) (fun _ _ _ ab bc => Nat.lt_trans bc ab) r.points
        (fun p hp => by simpa [forward] using step p hp)
    have middle := sorted.sublist
      ((List.sublist_append_left (r.marks.map Prod.fst) [r.finish]).trans (List.sublist_cons_self _ _))
    have hm : r.marks.Pairwise (fun a b => b.1 < a.1) := List.pairwise_map.mp middle
    simpa [Run.marksLeftToRight, forward, List.pairwise_reverse] using hm
  · have sorted : r.points.Pairwise (· < ·) :=
      pairwise_of_adjacent (lt := (· < ·)) (fun _ _ _ ab bc => Nat.lt_trans ab bc) r.points
        (fun p hp => by simpa [forward] using step p hp)
    have middle := sorted.sublist
      ((List.sublist_append_left (r.marks.map Prod.fst) [r.finish]).trans (List.sublist_cons_self _ _))
    simpa [Run.marksLeftToRight, forward, List.pairwise_map] using middle

private theorem sublist_of_matching {α : Type} (coord : α → Nat) :
    ∀ {top bottom : List α},
      top.Pairwise (fun a b => coord a < coord b) →
      bottom.Pairwise (fun a b => coord a < coord b) →
      (∀ a ∈ top, a ∈ bottom) → top.Sublist bottom := by
  intro top bottom
  induction bottom generalizing top with
  | nil =>
    intro _ _ incl
    have empty : top = [] := List.eq_nil_iff_forall_not_mem.mpr
      (fun a ha => List.not_mem_nil (incl a ha))
    subst top
    exact .slnil
  | cons b bs ih =>
    intro ht hb incl
    cases top with
    | nil => exact List.nil_sublist _
    | cons a as =>
      obtain ⟨laterTop, tailTop⟩ := List.pairwise_cons.mp ht
      obtain ⟨laterBottom, tailBottom⟩ := List.pairwise_cons.mp hb
      by_cases eq : a = b
      · subst a
        apply List.Sublist.cons_cons
        apply ih tailTop tailBottom
        intro x hx
        rcases List.mem_cons.mp (incl x (List.mem_cons_of_mem b hx)) with eq | hm
        · subst x
          exact (Nat.lt_irrefl _ (laterTop b hx)).elim
        · exact hm
      · have ha : a ∈ bs := (List.mem_cons.mp (incl a List.mem_cons_self)).resolve_left eq
        apply List.Sublist.cons
        apply ih ht tailBottom
        intro x hx
        rcases List.mem_cons.mp (incl x hx) with he | hm
        · subst x
          rcases List.mem_cons.mp hx with ba | later
          · exact (eq ba.symm).elim
          · exact (Nat.lt_asymm (laterTop b later) (laterBottom a ha)).elim
        · exact hm

theorem Run.start_ne_finish (r : Run) (h : r.wellOrdered = true) : r.start ≠ r.finish := by
  have step := List.all_eq_true.mp h
  have finishMem : r.finish ∈ r.marks.map Prod.fst ++ [r.finish] := by simp
  cases forward : r.forward
  · have sorted : r.points.Pairwise (fun a b => b < a) :=
      pairwise_of_adjacent (lt := fun a b : Nat => b < a) (fun _ _ _ ab bc => Nat.lt_trans bc ab) r.points
        (fun p hp => by simpa [forward] using step p hp)
    exact Nat.ne_of_gt ((List.pairwise_cons.mp sorted).1 _ finishMem)
  · have sorted : r.points.Pairwise (· < ·) :=
      pairwise_of_adjacent (lt := (· < ·)) (fun _ _ _ ab bc => Nat.lt_trans ab bc) r.points
        (fun p hp => by simpa [forward] using step p hp)
    exact Nat.ne_of_lt ((List.pairwise_cons.mp sorted).1 _ finishMem)

/-- Every marker is strictly inside its own run. -/
theorem Run.mark_inside (r : Run) (h : r.wellOrdered = true)
    {m : Nat × Ray} (hm : m ∈ r.marks) : r.left < m.1 ∧ m.1 < r.right := by
  have step := List.all_eq_true.mp h
  have mem : m.1 ∈ r.marks.map Prod.fst := List.mem_map_of_mem hm
  cases forward : r.forward
  · have sorted := pairwise_of_adjacent (lt := fun a b : Nat => b < a)
      (fun _ _ _ ab bc => Nat.lt_trans bc ab) r.points
      (fun p hp => by simpa [forward] using step p hp)
    have ⟨first, tail⟩ := List.pairwise_cons.mp sorted
    have across := (List.pairwise_append.mp tail).2.2
    have left : r.finish < m.1 := across _ mem _ (by simp)
    have right : m.1 < r.start := first _ (List.mem_append_left _ mem)
    simpa [Run.left, Run.right, Nat.min_eq_right (Nat.le_of_lt (Nat.lt_trans left right)),
      Nat.max_eq_left (Nat.le_of_lt (Nat.lt_trans left right))] using And.intro left right
  · have sorted := pairwise_of_adjacent (lt := (· < ·))
      (fun _ _ _ ab bc => Nat.lt_trans ab bc) r.points
      (fun p hp => by simpa [forward] using step p hp)
    have ⟨first, tail⟩ := List.pairwise_cons.mp sorted
    have across := (List.pairwise_append.mp tail).2.2
    have left : r.start < m.1 := first _ (List.mem_append_left _ mem)
    have right : m.1 < r.finish := across _ mem _ (by simp)
    simpa [Run.left, Run.right, Nat.min_eq_left (Nat.le_of_lt (Nat.lt_trans left right)),
      Nat.max_eq_right (Nat.le_of_lt (Nat.lt_trans left right))] using And.intro left right

/-- A finite strip where the bottom run covers the top markers in the window
admits an order-preserving matching of those rays. Both marker sequences are
read in increasing x order. -/
theorem strip_sublist {runs : List Run} (h : check runs = true)
    {top bottom : Run} (ht : top ∈ runs) (hb : bottom ∈ runs)
    (height : bottom.height < top.height) (left right : Nat)
    (covers : ∀ x, left < x → x < right → bottom.covers x = true) :
    let window : Nat × Ray → Bool := fun mark => left < mark.1 && mark.1 < right
    (top.marksLeftToRight.filter window).Sublist (bottom.marksLeftToRight.filter window) := by
  dsimp
  have ordered := ordered_of_check h
  have mem_sorted (r : Run) (mark : Nat × Ray) :
      mark ∈ r.marksLeftToRight ↔ mark ∈ r.marks := by
    cases hr : r.forward <;> simp [Run.marksLeftToRight, hr]
  apply sublist_of_matching Prod.fst
    ((top.marks_increasing (List.all_eq_true.mp ordered _ ht)).sublist List.filter_sublist)
    ((bottom.marks_increasing (List.all_eq_true.mp ordered _ hb)).sublist List.filter_sublist)
  intro mark hm
  obtain ⟨onTop, window⟩ := List.mem_filter.mp hm
  have side := Bool.and_eq_true_iff.mp window
  exact List.mem_filter.mpr ⟨(mem_sorted bottom mark).mpr
    (match_of_check h ht hb ((mem_sorted top mark).mp onTop) height
      (covers _ (of_decide_eq_true side.1) (of_decide_eq_true side.2))), window⟩

/-- The endpoints of a horizontal segment occur among the run's points. -/
theorem Run.segment_endpoints_mem {r : Run} {a b : Nat} (hab : (a, b) ∈ r.segments) :
    a ∈ r.points ∧ b ∈ r.points := by
  unfold Run.segments at hab
  split at hab
  · exact ⟨(List.of_mem_zip hab).1, List.mem_of_mem_tail (List.of_mem_zip hab).2⟩
  · exact ⟨List.mem_reverse.mp (List.of_mem_zip hab).1,
      List.mem_reverse.mp (List.mem_of_mem_tail (List.of_mem_zip hab).2)⟩

/-- Every point of a run lies between its ends. -/
theorem Run.point_between_edges {r : Run} (ordered : r.wellOrdered = true)
    {x : Nat} (mem : x ∈ r.points) : r.left ≤ x ∧ x ≤ r.right := by
  rcases List.mem_cons.mp mem with rfl | tail
  · exact ⟨Nat.min_le_left .., Nat.le_max_left ..⟩
  · rcases List.mem_append.mp tail with mark | finish
    · obtain ⟨m, hm, rfl⟩ := List.mem_map.mp mark
      exact ⟨Nat.le_of_lt (r.mark_inside ordered hm).1, Nat.le_of_lt (r.mark_inside ordered hm).2⟩
    · obtain rfl := List.mem_singleton.mp finish
      exact ⟨Nat.min_le_right .., Nat.le_max_right ..⟩

/-- A run point strictly between the ends comes from a marker. -/
theorem Run.marker_of_interior_point {r : Run} {x : Nat} (mem : x ∈ r.points)
    (lo : r.left < x) (hi : x < r.right) : ∃ m ∈ r.marks, m.1 = x := by
  have neStart : x ≠ r.start := by
    intro eq
    rw [eq] at lo hi
    unfold Run.left at lo
    unfold Run.right at hi
    omega
  have neFinish : x ≠ r.finish := by
    intro eq
    rw [eq] at lo hi
    unfold Run.left at lo
    unfold Run.right at hi
    omega
  have tail := (List.mem_cons.mp mem).resolve_left neStart
  exact List.mem_map.mp ((List.mem_append.mp tail).resolve_right fun h => neFinish (List.mem_singleton.mp h))

/-- Points of a run in increasing horizontal order. -/
def Run.pointsLeftToRight (r : Run) : List Nat :=
  if r.forward then r.points else r.points.reverse

/-- Horizontal order starts at the left endpoint and ends at the right endpoint. -/
theorem Run.pointsLeftToRight_eq (r : Run) :
    r.pointsLeftToRight = r.left :: (r.marksLeftToRight.map Prod.fst ++ [r.right]) := by
  by_cases direction : r.start < r.finish
  · have forward : r.forward = true := by simp [Run.forward, direction]
    simp [Run.pointsLeftToRight, Run.points, Run.marksLeftToRight, forward, Run.left, Run.right,
      Nat.min_eq_left (Nat.le_of_lt direction), Nat.max_eq_right (Nat.le_of_lt direction)]
  · have forward : r.forward = false := by simp [Run.forward, direction]
    have reverse := Nat.le_of_not_gt direction
    simp [Run.pointsLeftToRight, Run.points, Run.marksLeftToRight, forward, Run.left, Run.right,
      Nat.min_eq_right reverse, Nat.max_eq_left reverse, List.reverse_append, ← List.map_reverse]

theorem Run.pointsLeftToRight_increasing {r : Run} (ordered : r.wellOrdered = true) :
    r.pointsLeftToRight.Pairwise (· < ·) := by
  have step := List.all_eq_true.mp ordered
  cases direction : r.forward
  · have reversed := pairwise_of_adjacent (lt := fun x y : Nat => y < x)
      (fun _ _ _ ab bc => Nat.lt_trans bc ab) r.points (fun p hp => by simpa [direction] using step p hp)
    simpa only [Run.pointsLeftToRight, direction, Bool.false_eq_true, ↓reduceIte] using
      (List.pairwise_reverse.mpr reversed : r.points.reverse.Pairwise (· < ·))
  · simpa only [Run.pointsLeftToRight, direction, ↓reduceIte] using
      pairwise_of_adjacent (lt := fun x y : Nat => x < y) (fun _ _ _ ab bc => Nat.lt_trans ab bc) r.points
        (fun p hp => by simpa [direction] using step p hp)

theorem Run.mem_pointsLeftToRight {r : Run} {x : Nat} :
    x ∈ r.pointsLeftToRight ↔ x ∈ r.points := by
  cases h : r.forward <;> simp [Run.pointsLeftToRight, h]

theorem rel_of_adjacent {α : Type _} {rel : α → α → Prop} {xs : List α}
    (ordered : xs.Pairwise rel) {p : α × α} (member : p ∈ xs.zip xs.tail) : rel p.1 p.2 := by
  induction xs with
  | nil => simp at member
  | cons a tail ih =>
    cases tail with
    | nil => simp at member
    | cons b rest =>
      change p ∈ (a, b) :: (b :: rest).zip rest at member
      rcases List.mem_cons.mp member with rfl | later
      · exact (List.pairwise_cons.mp ordered).1 _ List.mem_cons_self
      · exact ih (List.pairwise_cons.mp ordered).2 later

/-- The increasing segment order is independent of traversal direction. -/
theorem Run.segment_lt {r : Run} (ordered : r.wellOrdered = true) {a b : Nat}
    (mem : (a, b) ∈ r.segments) : a < b := by
  exact rel_of_adjacent (r.pointsLeftToRight_increasing ordered) mem

private theorem zip_cannot_straddle_point {xs : List Nat} (sorted : xs.Pairwise (· < ·))
    {a b x : Nat} (adjacent : (a, b) ∈ xs.zip xs.tail) (point : x ∈ xs) :
    ¬ (a < x ∧ x < b) := by
  induction xs with
  | nil => simp at point
  | cons first tail ih =>
    cases tail with
    | nil => simp at adjacent
    | cons next rest =>
      have order := List.pairwise_cons.mp sorted
      change (a, b) ∈ (first, next) :: (next :: rest).zip rest at adjacent
      rcases List.mem_cons.mp adjacent with firstGap | later
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj firstGap
        rcases List.mem_cons.mp point with rfl | inTail
        · exact fun h => (Nat.lt_irrefl _ h.1)
        · rcases List.mem_cons.mp inTail with rfl | inRest
          · exact fun h => (Nat.lt_irrefl _ h.2)
          · exact fun h => Nat.lt_asymm h.2 ((List.pairwise_cons.mp order.2).1 _ inRest)
      · rcases List.mem_cons.mp point with rfl | inTail
        · exact fun h => Nat.lt_asymm h.1 (order.1 _ (List.of_mem_zip later).1)
        · exact ih order.2 later inTail

/-- The interior of a segment contains none of the run's points. -/
theorem Run.no_point_inside_segment {r : Run} (ordered : r.wellOrdered = true)
    {a b x : Nat} (seg : (a, b) ∈ r.segments) (point : x ∈ r.points) :
    ¬ (a < x ∧ x < b) :=
  zip_cannot_straddle_point (r.pointsLeftToRight_increasing ordered) seg (Run.mem_pointsLeftToRight.mpr point)

/-- Distinct segments of one run have disjoint interiors. -/
theorem Run.segments_separated {r : Run} (ordered : r.wellOrdered = true)
    {a b c d : Nat} (ab : (a, b) ∈ r.segments) (cd : (c, d) ∈ r.segments)
    (distinct : (a, b) ≠ (c, d)) : b ≤ c ∨ d ≤ a := by
  obtain ⟨pa, pb⟩ := Run.segment_endpoints_mem ab
  obtain ⟨pc, pd⟩ := Run.segment_endpoints_mem cd
  have noneA := r.no_point_inside_segment ordered ab pc
  have noneB := r.no_point_inside_segment ordered ab pd
  have noneC := r.no_point_inside_segment ordered cd pa
  have noneD := r.no_point_inside_segment ordered cd pb
  have ltAB := r.segment_lt ordered ab
  have ltCD := r.segment_lt ordered cd
  by_cases sameA : a = c <;> by_cases sameB : b = d
  · exact (distinct (Prod.ext sameA sameB)).elim
  all_goals omega

end MapFolding.RayDiagram
