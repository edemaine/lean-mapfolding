import MapFolding.ExteriorCapOrders

/-! Move the right boundary of a run and attach unmarked caps.
Stagger the three ports so that each connector stays clear of the others. -/

namespace MapFolding.RayDiagram

open RayMatching

/-- Move the right boundary of one run, keeping all of its points
strictly inside the boundary fixed. -/
def Run.moveRightBoundary (r : Run) (line new : Nat) : Run :=
  r.reindex (fun x => if x = line then new else x) id

private theorem moveRightBoundary_order {r : Run} {line new : Nat}
    (ordered : r.wellOrdered = true) (right : r.right ≤ line) (outward : line ≤ new) :
    CoordinateOrder [r] (fun x => if x = line then new else x) id := by
  refine ⟨?_, fun _ _ => Iff.rfl⟩
  intro a b am bm
  rw [abscissas, List.flatMap_singleton] at am bm
  have atMost (x : Nat) (mem : x ∈ r.points) : x ≤ line :=
    (r.point_between_edges ordered mem).2.trans right
  have alo := atMost a am
  have blo := atMost b bm
  by_cases atA : a = line <;> by_cases atB : b = line <;> simp only [atA, atB, ite_true, ite_false] <;> omega

namespace ThreeRayCapsInternal

theorem moveRightBoundary_marks_of_below {r : Run} {line new : Nat}
    (marks : ∀ m ∈ r.marks, m.1 < line) :
    (r.moveRightBoundary line new).marks = r.marks := by
  change r.marks.map (fun m => ((if m.1 = line then new else m.1), m.2)) = r.marks
  conv_rhs => rw [← List.map_id r.marks]
  exact List.map_congr_left (fun m mem => by simp [(marks m mem).ne])

end ThreeRayCapsInternal

open ThreeRayCapsInternal

/-- Moving a right port keeps its left endpoint, marks, and heading. -/
theorem moveRightBoundary_data {r : Run} {line new : Nat}
    (ordered : r.wellOrdered = true) (right : r.right ≤ line) (outward : line ≤ new) :
    let moved := r.moveRightBoundary line new
    moved.left = r.left ∧ moved.right = (if r.right = line then new else r.right) ∧
      moved.marks = r.marks ∧ moved.forward = r.forward := by
  let moved := r.moveRightBoundary line new
  have width := r.start_ne_finish ordered
  have start := (le_max_left r.start r.finish).trans right
  have finish := (le_max_right r.start r.finish).trans right
  have unchanged : moved.marks = r.marks :=
    moveRightBoundary_marks_of_below (fun m mem => (r.mark_inside ordered mem).2.trans_le right)
  refine ⟨?_, ?_, unchanged, ?_⟩
  all_goals
    rcases lt_or_gt_of_ne width with heading | heading
    · by_cases atEnd : r.finish = line <;>
        simp [Run.moveRightBoundary, Run.reindex, Run.left, Run.right, Run.forward,
          min_eq_left heading.le, max_eq_right heading.le, atEnd, start, start.trans outward, heading.trans_le finish,
          (heading.trans_le finish).ne, heading, show r.start < new from (heading.trans_le finish).trans_le outward]
    · by_cases atStart : r.start = line <;>
        simp [Run.moveRightBoundary, Run.reindex, Run.left, Run.right, Run.forward,
          min_eq_right heading.le, max_eq_left heading.le, atStart, finish, finish.trans outward,
          (heading.trans_le start).ne, heading.not_gt, show ¬ new < r.finish from
            ((heading.trans_le start).trans_le outward).not_gt]

private theorem moveRightBoundary_covers {r : Run} {line new x : Nat}
    (ordered : r.wellOrdered = true) (right : r.right ≤ line) (outward : line ≤ new)
    (inside : x < line) :
    (r.moveRightBoundary line new).covers x = r.covers x := by
  obtain ⟨left, edge, _, _⟩ := moveRightBoundary_data ordered right outward
  simp only [Run.covers, left, edge]
  by_cases atLine : r.right = line
  · simp [atLine, inside.le, inside.le.trans outward]
  · simp [atLine]

/-- Any right-boundary endpoints of a clipped drawing can move outward
independently. Coverage and visibility at all original ray markers agree,
and a covered extended segment was covered before the extension. -/
theorem RunConditions.moveRightBoundary {runs : List Run} {line : Nat}
    (conditions : RunConditions runs) (new : Run → Nat)
    (within : ∀ r ∈ runs, r.right ≤ line) (outward : ∀ r ∈ runs, line ≤ new r) :
    RunConditions (runs.map (fun r => r.moveRightBoundary line (new r))) := by
  let move (r : Run) := r.moveRightBoundary line (new r)
  let after := runs.map move
  let f (r : Run) (x : Nat) := if x = line then new r else x
  have ordered (r : Run) (mem : r ∈ runs) := List.all_eq_true.mp conditions.ordered r mem
  have data (r : Run) (mem : r ∈ runs) := moveRightBoundary_data (ordered r mem) (within r mem) (outward r mem)
  have mark (r : Run) (mem : r ∈ runs) (m : Mark) (marked : m ∈ r.marks) : m.1 < line :=
    (r.mark_inside (ordered r mem) marked).2.trans_le (within r mem)
  have cover (r : Run) (mem : r ∈ runs) (x : Nat) (inside : x < line) :
      (move r).covers x = r.covers x :=
    moveRightBoundary_covers (ordered r mem) (within r mem) (outward r mem) inside
  have coverUnit (r : Run) (mem : r ∈ runs) (x : Nat) (inside : x < line) :
      (move r).left ≤ x ∧ x < (move r).right ↔ r.left ≤ x ∧ x < r.right := by
    obtain ⟨left, right, _, _⟩ := data r mem
    change (move r).left = _ at left
    change (move r).right = _ at right
    rw [left, right]
    by_cases edge : r.right = line
    · simp [edge, inside, inside.trans_le (outward r mem)]
    · simp [edge]
  have visibleAt (r s : Run) (sm : s ∈ runs) (x : Nat) (inside : x < line) :
      visible after (move r) (move s) x = visible runs r s x := by
    have any : (after.any (fun p => r.height < p.height && p.height < s.height && p.covers x)) =
        (runs.any (fun p => r.height < p.height && p.height < s.height && p.covers x)) := by
      unfold after
      rw [List.any_map]
      apply Bool.eq_iff_iff.mpr
      simp only [List.any_eq_true, Function.comp_apply]
      constructor <;> rintro ⟨t, tm, check⟩
      · refine ⟨t, tm, ?_⟩
        change ((r.height < t.height && t.height < s.height) && (move t).covers x) = true at check
        rwa [cover t tm x inside] at check
      · refine ⟨t, tm, ?_⟩
        change ((r.height < t.height && t.height < s.height) && (move t).covers x) = true
        rwa [cover t tm x inside]
    change (decide (r.height < s.height) && (move s).covers x &&
      !(after.any (fun p => r.height < p.height && p.height < s.height && p.covers x))) = _
    unfold visible
    rw [cover s sm x inside, any]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [List.all_map, List.all_eq_true, Function.comp_apply]
    intro r mem
    exact ((moveRightBoundary_order (ordered r mem) (within r mem) (outward r mem)).wellOrdered
      List.mem_cons_self).trans (ordered r mem)
  · simpa only [after, List.map_map, Function.comp_def, move, Run.moveRightBoundary, Run.reindex, id]
      using conditions.heights
  · simp only [matchingRays, List.all_map, List.all_eq_true, Function.comp_apply]
    intro r mem m marked s sm
    have sameMarks : (move r).marks = r.marks := (data r mem).2.2.1
    have oldMark : m ∈ r.marks := sameMarks ▸ marked
    have otherMarks : (move s).marks = s.marks := (data s sm).2.2.1
    rw [cover s sm m.1 (mark r mem m oldMark), otherMarks]
    exact List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp conditions.matched r mem) m oldMark) s sm
  · simp only [balancedSegments, List.all_map, List.all_eq_true, Function.comp_apply]
    intro r mem
    rintro ⟨a,b⟩ seg
    have segmentEq : (move r).segments = r.segments.map (fun (p,q) => (f r p, f r q)) :=
      (moveRightBoundary_order (ordered r mem) (within r mem) (outward r mem)).segments List.mem_cons_self
    rw [segmentEq] at seg
    obtain ⟨⟨l,u⟩, oldSeg, eq⟩ := List.mem_map.mp seg
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    have uLe := (r.point_between_edges (ordered r mem) (r.segment_endpoints_mem oldSeg).2).2.trans (within r mem)
    have lLt := (r.segment_lt (ordered r mem) oldSeg).trans_le uLe
    have fixed : f r l = l := by simp [f, lLt.ne]
    have extended : u ≤ f r u := by
      by_cases edge : u = line <;> simp [f, edge, outward r mem]
    have balanced : visibleBalance after (move r) (f r l) (f r u) = visibleBalance runs r l u := by
      rw [fixed]
      let net (rs : List Run) (s top : Run) (hi : Nat) :=
        balanceWhere (fun (x, _) => l < x && x < hi && visible rs s top x) s.marks
      change (after.map (fun s => net after s (move r) (f r u))).sum =
        (runs.map (fun s => net runs s r u)).sum
      simp only [after, List.map_map]
      congr 1
      apply List.map_congr_left
      intro s sm
      change net after (move s) (move r) (f r u) = net runs s r u
      unfold net balanceWhere
      have sameMarks : (move s).marks = s.marks := (data s sm).2.2.1
      rw [sameMarks]
      congr 2
      apply List.filter_congr
      rintro ⟨x, c⟩ marked
      have inside : x < line := mark s sm (x,c) marked
      have below : (x < f r u) = (x < u) := by
        apply propext
        by_cases edge : u = line <;> simp [f, edge, inside, inside.trans_le (outward r mem)]
      simp only [below, visibleAt s r mem x inside]
    change (!constrained after (move r) (f r l) (f r u) ||
      visibleBalance after (move r) (f r l) (f r u) == 0) = true
    by_cases constrainedNew : constrained after (move r) (f r l) (f r u) = true
    · have old : constrained runs r l u = true := by
        apply (constrained_iff runs r l u).mpr
        intro x lo hi
        obtain ⟨t, tm, ht, spans⟩ := (constrained_iff ..).mp constrainedNew x (fixed.symm ▸ lo)
          (hi.trans_le extended)
        obtain ⟨s, sm, rfl⟩ := List.mem_map.mp tm
        exact ⟨s, sm, ht, (coverUnit s sm x (hi.trans_le uLe)).mp spans⟩
      have balance := List.all_eq_true.mp (List.all_eq_true.mp conditions.balanced r mem) (l,u) oldSeg
      simpa [constrainedNew, balanced, old] using balance
    · simp [Bool.eq_false_iff.mpr constrainedNew]

/-- Moving boundary endpoints preserves every connector whose station
lies strictly inside the clipping line. -/
theorem joins_moveRightBoundary {runs : List Run} {line : Nat}
    (conditions : RunConditions runs) (new : Run → Nat)
    (within : ∀ r ∈ runs, r.right ≤ line) (outward : ∀ r ∈ runs, line ≤ new r)
    {a b : Run} (am : a ∈ runs) (bm : b ∈ runs) (aBefore : a.finish < line) (bBefore : b.start < line) :
    let move (r : Run) := r.moveRightBoundary line (new r)
    joins (runs.map move) (move a) (move b) = joins runs a b := by
  let move (r : Run) := r.moveRightBoundary line (new r)
  have ordered (r : Run) (mem : r ∈ runs) := List.all_eq_true.mp conditions.ordered r mem
  have aEnds : (move a).finish = a.finish := by simp [move, Run.moveRightBoundary, Run.reindex, aBefore.ne]
  have bStarts : (move b).start = b.start := by simp [move, Run.moveRightBoundary, Run.reindex, bBefore.ne]
  have direction (r : Run) (mem : r ∈ runs) : (move r).forward = r.forward :=
    (moveRightBoundary_data (ordered r mem) (within r mem) (outward r mem)).2.2.2
  have tests : (runs.map move).all (fun c =>
        !(decide (min a.height b.height < c.height ∧ c.height < max a.height b.height) && c.covers a.finish)) =
      runs.all (fun c =>
        !(decide (min a.height b.height < c.height ∧ c.height < max a.height b.height) && c.covers a.finish)) := by
    rw [List.all_map]
    apply Bool.eq_iff_iff.mpr
    simp only [List.all_eq_true, Function.comp_apply]
    constructor
    · intro h r mem
      have eq := moveRightBoundary_covers (ordered r mem) (within r mem) (outward r mem) aBefore
      have check := h r mem
      change (!(decide (min a.height b.height < r.height ∧ r.height < max a.height b.height) &&
        (move r).covers a.finish)) = true at check
      rwa [eq] at check
    · intro h r mem
      have eq := moveRightBoundary_covers (ordered r mem) (within r mem) (outward r mem) aBefore
      change (!(decide (min a.height b.height < r.height ∧ r.height < max a.height b.height) &&
        (move r).covers a.finish)) = true
      rw [eq]
      exact h r mem
  change joins (runs.map move) (move a) (move b) = joins runs a b
  unfold joins
  rw [direction a am, direction b bm, aEnds, bStarts]
  exact congrArg (fun test => (a.finish == b.start && a.forward != b.forward && test)) tests

/-- Several unmarked caps can be added above a checked set of runs.
The lowest cap overhangs everything below it and screens all lower
marks from the higher caps. -/
theorem RunConditions.append_unmarked_caps {core caps : List Run} {screen : Run}
    (valid : RunConditions core) (screenMem : screen ∈ caps)
    (distinct : ((core ++ caps).map Run.height).Nodup)
    (high : ∀ r ∈ core, ∀ cap ∈ caps, r.height < cap.height)
    (aboveScreen : ∀ cap ∈ caps, cap ≠ screen → screen.height < cap.height)
    (ordered : ∀ cap ∈ caps, cap.wellOrdered = true)
    (unmarked : ∀ cap ∈ caps, cap.marks = [])
    (overhang : ∀ r ∈ core, screen.left < r.left)
    (screens : ∀ r ∈ core, ∀ m ∈ r.marks, screen.covers m.1 = true) :
    RunConditions (core ++ caps) := by
  apply (RunConditions.iff_checks_against_lower _).mpr
  refine ⟨distinct, ?_⟩
  intro r mem
  rcases List.mem_append.mp mem with original | added
  · have below : RayDiagram.belowHeight (core ++ caps) r.height = RayDiagram.belowHeight core r.height := by
      have noCaps : (caps.filter (fun cap => cap.height < r.height)) = [] :=
        List.filter_eq_nil_iff.mpr (fun cap cm => by simp [(high r original cap cm).not_gt])
      simp [RayDiagram.belowHeight, List.filter_append, noCaps]
    rw [below]
    exact ((RunConditions.iff_checks_against_lower _).mp valid).2 r original
  refine ⟨ordered r added, by simp [unmarked r added], ?_⟩
  intro l u seg covered
  by_cases low : r = screen
  · subst r
    have below : RayDiagram.belowHeight (core ++ caps) screen.height = core := by
      have noCaps : (caps.filter (fun cap => cap.height < screen.height)) = [] :=
        List.filter_eq_nil_iff.mpr (fun cap cm => by
          by_cases eq : cap = screen
          · simp [eq]
          · simp [(aboveScreen cap cm eq).not_gt])
      have allCore : (core.filter (fun r => r.height < screen.height)) = core :=
        List.filter_eq_self.mpr (fun r rm => decide_eq_true (high r rm screen screenMem))
      simp [RayDiagram.belowHeight, List.filter_append, allCore, noCaps]
    rw [below] at covered
    have shape : screen.segments = [(screen.left, screen.right)] := by
      have dir := ordered screen added
      have different := screen.start_ne_finish dir
      cases heading : screen.forward
      · have lt : screen.finish < screen.start := lt_of_le_of_ne
          (Nat.le_of_not_gt (of_decide_eq_false heading)) different.symm
        simp [Run.segments, Run.points, Run.left, Run.right, heading, unmarked screen added,
          min_eq_right lt.le, max_eq_left lt.le]
      · have lt := of_decide_eq_true heading
        simp [Run.segments, Run.points, Run.left, Run.right, heading, unmarked screen added,
          min_eq_left lt.le, max_eq_right lt.le]
    rw [shape, List.mem_singleton] at seg
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj seg
    have width := screen.segment_lt (ordered screen added) (shape.symm ▸ List.mem_singleton_self _)
    obtain ⟨s, sm, _, lo, _⟩ := (constrained_iff ..).mp covered screen.left le_rfl width
    exact False.elim ((overhang s sm).not_ge lo)
  · let lower := RayDiagram.belowHeight (core ++ caps) r.height
    have screenLow : screen ∈ lower :=
      mem_belowHeight.mpr ⟨List.mem_append_right _ screenMem, aboveScreen r added low⟩
    change visibleBalance lower r l u = 0
    unfold visibleBalance
    apply List.sum_eq_zero
    intro amount contains
    obtain ⟨s, sm, rfl⟩ := List.mem_map.mp contains
    rcases List.mem_append.mp (mem_belowHeight.mp sm).1 with old | cap
    · have empty : s.marks.filter (fun m => l < m.1 && m.1 < u && visible lower s r m.1) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro m mm
        have blocks : lower.any (fun t => s.height < t.height && t.height < r.height && t.covers m.1) = true :=
          List.any_eq_true.mpr ⟨screen, screenLow, by
            simp [high s old screen screenMem, aboveScreen r added low, screens s old m mm]⟩
        simp [visible, blocks]
      simp [balanceWhere, empty, balance]
    · simp [balanceWhere, unmarked s cap, balance]

/-- The right endpoint of a staggered port. -/
def boundaryPortX (line top : Nat) (r : Run) : Nat :=
  line + 1 + (top - r.height)

/-- The height of the cap attached to a staggered port. -/
def boundaryCapHeight (top : Nat) (r : Run) : Nat :=
  top + 1 + (top - r.height)

namespace ThreeRayCapsInternal

/-- At a staggered boundary port, no run strictly between the port and its
cap can cross the connector. The cap farther out has the greater height. -/
theorem clear_between_port_and_cap {core caps : List Run} {line top : Nat}
    (valid : RunConditions core)
    (within : ∀ r ∈ core, r.right ≤ line) (below : ∀ r ∈ core, r.height ≤ top)
    (capData : ∀ s ∈ caps, ∃ r ∈ core, s.height = boundaryCapHeight top r ∧ s.right = boundaryPortX line top r)
    {r : Run} (rm : r ∈ core) :
    let move (r : Run) := r.moveRightBoundary line (boundaryPortX line top r)
    ∀ s ∈ core.map move ++ caps,
      r.height < s.height → s.height < boundaryCapHeight top r →
      s.covers (boundaryPortX line top r) = false := by
  let move (r : Run) := r.moveRightBoundary line (boundaryPortX line top r)
  have portBeyond (t : Run) : line < boundaryPortX line top t := by unfold boundaryPortX; omega
  change ∀ s ∈ core.map move ++ caps, r.height < s.height → s.height < boundaryCapHeight top r →
    s.covers (boundaryPortX line top r) = false
  intro s mem low high
  have heightRight : s.right < boundaryPortX line top r := by
    rcases List.mem_append.mp mem with old | new
    · obtain ⟨t, tm, rfl⟩ := List.mem_map.mp old
      have right := (moveRightBoundary_data (List.all_eq_true.mp valid.ordered t tm)
        (within t tm) (portBeyond t).le).2.1
      change (move t).right = _ at right
      rw [right]
      by_cases atLine : t.right = line
      · rw [ite_eq_left atLine]
        have topT := below t tm
        change r.height < t.height at low
        unfold boundaryPortX
        omega
      · rw [ite_eq_right atLine]
        exact (within t tm).trans_lt (portBeyond r)
    · obtain ⟨t, tm, height, far⟩ := capData s new
      rw [height] at high
      rw [far]
      have topR := below r rm
      unfold boundaryCapHeight at high
      unfold boundaryPortX
      omega
  simp [Run.covers, heightRight.not_ge]

def capTowardLeft (line top far : Nat) (r : Run) : Run :=
  ⟨boundaryPortX line top r, far, boundaryCapHeight top r, []⟩

def capTowardRight (line top far : Nat) (r : Run) : Run :=
  ⟨far, boundaryPortX line top r, boundaryCapHeight top r, []⟩

end ThreeRayCapsInternal

/-- An unmarked run connecting a staggered port to a far endpoint. -/
def boundaryCap (line top far : Nat) (r : Run) : Run :=
  if r.forward then capTowardLeft line top far r else capTowardRight line top far r

theorem boundaryCap_bounds {line top far : Nat} (r : Run) (below : far < line) :
    (boundaryCap line top far r).left = far ∧
      (boundaryCap line top far r).right = boundaryPortX line top r ∧
      (boundaryCap line top far r).height = boundaryCapHeight top r ∧
      (boundaryCap line top far r).forward = !r.forward ∧
      (boundaryCap line top far r).marks = [] := by
  have width : far < boundaryPortX line top r := by unfold boundaryPortX; omega
  cases heading : r.forward
  · simp only [boundaryCap, heading, Bool.false_eq_true, ite_false]
    simp [capTowardRight, Run.left, Run.right, Run.forward, min_eq_left width.le, max_eq_right width.le, width]
  · simp only [boundaryCap, heading, ite_true]
    simp [capTowardLeft, Run.left, Run.right, Run.forward, min_eq_right width.le, max_eq_left width.le, width.not_gt]


/-- Capping any nonempty collection of staggered boundary ports
preserves the horizontal run conditions. The cap endpoints on the far
side must all be beyond the original runs. -/
theorem RunConditions.move_and_add_boundary_caps {core ports : List Run} {line top : Nat}
    (valid : RunConditions core) (portRuns : ports.Sublist core) (nonempty : ports ≠ [])
    (within : ∀ r ∈ core, r.right ≤ line) (heights : ∀ r ∈ core, r.height ≤ top)
    (far : Run → Nat) (overhang : ∀ p ∈ ports, ∀ r ∈ core, far p < r.left) :
    RunConditions (core.map (fun r => r.moveRightBoundary line (boundaryPortX line top r)) ++
      ports.map (fun r => boundaryCap line top (far r) r)) := by
  classical
  let cut (r : Run) := boundaryPortX line top r
  let move (r : Run) := r.moveRightBoundary line (cut r)
  let cap (r : Run) := boundaryCap line top (far r) r
  let moved := core.map move
  let caps := ports.map cap
  have pastLine (r : Run) : line < cut r := by unfold cut boundaryPortX; omega
  have farSide (p : Run) (pm : p ∈ ports) : far p < line := by
    have upper := within p (portRuns.subset pm)
    have w : p.left ≤ p.right := by unfold Run.left Run.right; omega
    exact (overhang p pm p (portRuns.subset pm)).trans_le (w.trans upper)
  have data (r : Run) (rm : r ∈ core) :=
    moveRightBoundary_data (List.all_eq_true.mp valid.ordered r rm) (within r rm) (pastLine r).le
  have capData (p : Run) (pm : p ∈ ports) := boundaryCap_bounds (top := top) p (farSide p pm)
  have portValid : RunConditions moved := valid.moveRightBoundary _ within (fun r _ => (pastLine r).le)
  have portDistinct : (ports.map Run.height).Nodup := (portRuns.map _).nodup valid.heights
  have capDistinct : (caps.map Run.height).Nodup := by
    change ((ports.map cap).map Run.height).Nodup
    rw [List.map_map]
    apply (List.nodup_map_iff_inj_on portDistinct.of_map).mpr
    intro p pp q qp equal
    change (boundaryCap line top (far p) p).height = (boundaryCap line top (far q) q).height at equal
    rw [(capData p pp).2.2.1, (capData q qp).2.2.1] at equal
    apply List.inj_on_of_nodup_map portDistinct pp qp
    have hp := heights p (portRuns.subset pp)
    have hq := heights q (portRuns.subset qp)
    unfold boundaryCapHeight at equal
    omega
  have high (r : Run) (rm : r ∈ moved) (s : Run) (sm : s ∈ caps) : r.height < s.height := by
    obtain ⟨R, Rm, rfl⟩ := List.mem_map.mp rm
    obtain ⟨S, Sm, rfl⟩ := List.mem_map.mp sm
    have bound := heights R Rm
    change R.height < (boundaryCap line top (far S) S).height
    rw [(capData S Sm).2.2.1]
    unfold boundaryCapHeight
    omega
  have distinct : ((moved ++ caps).map Run.height).Nodup := by
    rw [List.map_append, List.nodup_append]
    refine ⟨portValid.heights, capDistinct, ?_⟩
    intro x xm y ym
    obtain ⟨r, rm, rfl⟩ := List.mem_map.mp xm
    obtain ⟨s, sm, rfl⟩ := List.mem_map.mp ym
    exact (high r rm s sm).ne
  have capsNonempty : caps.toFinset.Nonempty := by
    obtain ⟨p, pm⟩ := List.exists_mem_of_ne_nil ports nonempty
    exact ⟨cap p, List.mem_toFinset.mpr (List.mem_map.mpr ⟨p,pm,rfl⟩)⟩
  obtain ⟨screen, inSet, lowest⟩ := Finset.exists_min_image caps.toFinset Run.height capsNonempty
  have screenMem : screen ∈ caps := List.mem_toFinset.mp inSet
  obtain ⟨p, pm, rfl⟩ := List.mem_map.mp screenMem
  have outer (r : Run) (mem : r ∈ moved) : (cap p).left < r.left := by
    obtain ⟨s, sm, rfl⟩ := List.mem_map.mp mem
    change (boundaryCap line top (far p) p).left < (move s).left
    rw [(capData p pm).1, (data s sm).1]
    exact overhang p pm s sm
  have screens (r : Run) (mem : r ∈ moved) (m : Mark) (mark : m ∈ r.marks) :
      (cap p).covers m.1 = true := by
    have left := outer r mem
    obtain ⟨s, sm, rfl⟩ := List.mem_map.mp mem
    have ms : m ∈ s.marks := (data s sm).2.2.1 ▸ mark
    obtain ⟨lo, hi⟩ := s.mark_inside (List.all_eq_true.mp valid.ordered s sm) ms
    have capLeft : (cap p).left ≤ m.1 := (left.trans ((data s sm).1 ▸ lo)).le
    have capRight : m.1 ≤ (cap p).right := by
      change m.1 ≤ (boundaryCap line top (far p) p).right
      rw [(capData p pm).2.1]
      exact (hi.trans_le (within s sm)).le.trans (pastLine p).le
    simp [Run.covers, capLeft, capRight]
  refine portValid.append_unmarked_caps screenMem distinct high ?_ ?_ ?_ outer screens
  · intro s sm notLowest
    exact lt_of_le_of_ne (lowest s (List.mem_toFinset.mpr sm))
      (fun eq => notLowest (List.inj_on_of_nodup_map capDistinct sm screenMem eq.symm))
  · intro s sm
    obtain ⟨t, tm, rfl⟩ := List.mem_map.mp sm
    have width : far t < boundaryPortX line top t := (farSide t tm).trans (pastLine t)
    change (boundaryCap line top (far t) t).wellOrdered = true
    cases heading : t.forward
    · simp only [boundaryCap, heading, Bool.false_eq_true, ite_false]
      simp [capTowardRight, Run.wellOrdered, Run.points, Run.forward, width]
    · simp only [boundaryCap, heading, ite_true]
      simp [capTowardLeft, Run.wellOrdered, Run.points, Run.forward, width, width.not_gt]
  · intro s sm
    obtain ⟨t, tm, rfl⟩ := List.mem_map.mp sm
    exact (capData t tm).2.2.2.2



end MapFolding.RayDiagram
