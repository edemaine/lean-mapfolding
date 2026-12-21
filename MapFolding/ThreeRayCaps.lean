import MapFolding.ExteriorCapOrders

/-! Cap the two left pieces of a three-ray separator. Independently
staggering the boundary ports preserves the horizontal run checks,
and the unmarked caps give a smaller checked word. -/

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

private theorem moveRightBoundary_marks_of_below {r : Run} {line new : Nat}
    (marks : ∀ m ∈ r.marks, m.1 < line) :
    (r.moveRightBoundary line new).marks = r.marks := by
  change r.marks.map (fun m => ((if m.1 = line then new else m.1), m.2)) = r.marks
  conv_rhs => rw [← List.map_id r.marks]
  exact List.map_congr_left (fun m mem => by simp [(marks m mem).ne])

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

/-- At a staggered boundary port, no run strictly between the port and its
cap can cross the connector. The cap farther out has the greater height. -/
private theorem clear_between_port_and_cap {core caps : List Run} {line top : Nat}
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

private def capTowardLeft (line top far : Nat) (r : Run) : Run :=
  ⟨boundaryPortX line top r, far, boundaryCapHeight top r, []⟩

private def capTowardRight (line top far : Nat) (r : Run) : Run :=
  ⟨far, boundaryPortX line top r, boundaryCapHeight top r, []⟩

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


/-- Cap the two pieces of the left slice at a three-ray separator. -/
def leftThreePortCap (pre middle : List Run) (a b c : Run) (line top : Nat) : List Run :=
  let move (r : Run) := r.moveRightBoundary line (boundaryPortX line top r)
  pre.map move ++ move a :: capTowardLeft line top 0 a :: capTowardRight line top 0 b ::
    move b :: (middle.map move ++ [move c, capTowardLeft line top 1 c])

private theorem leftThreePortCap_perm (pre middle : List Run) (a b c : Run) (line top : Nat) :
    let move (r : Run) := r.moveRightBoundary line (boundaryPortX line top r)
    ((pre ++ a :: b :: (middle ++ [c])).map move ++
      [capTowardLeft line top 0 a, capTowardRight line top 0 b, capTowardLeft line top 1 c]).Perm
      (leftThreePortCap pre middle a b c line top) := by
  let move (r : Run) := r.moveRightBoundary line (boundaryPortX line top r)
  let A := capTowardLeft line top 0 a
  let B := capTowardRight line top 0 b
  let C := capTowardLeft line top 1 c
  have p : ((move b :: (middle.map move ++ [move c])) ++ [A, B]).Perm
      ([A, B] ++ move b :: (middle.map move ++ [move c])) := List.perm_append_comm
  simpa [leftThreePortCap, move, A, B, C, List.map_append, List.append_assoc] using
    (p.append_right [C]).append_left (pre.map move ++ [move a])

private theorem leftThreePortCap_data {pre middle : List Run} {a b c : Run} {line top : Nat}
    (valid : RunConditions (pre ++ a :: b :: (middle ++ [c])))
    (within : ∀ r ∈ pre ++ a :: b :: (middle ++ [c]), r.right ≤ line)
    (below : ∀ r ∈ pre ++ a :: b :: (middle ++ [c]), r.height ≤ top)
    (positive : ∀ r ∈ pre ++ a :: b :: (middle ++ [c]), 1 < r.left)
    (heads : a.forward = true ∧ b.forward = false ∧ c.forward = true) :
    RunConditions (leftThreePortCap pre middle a b c line top) := by
  let core := pre ++ a :: b :: (middle ++ [c])
  let move (r : Run) := r.moveRightBoundary line (boundaryPortX line top r)
  let far (r : Run) := if r = c then 1 else 0
  have sub : [a,b,c].Sublist core :=
    ((List.sublist_append_right middle [c]).cons_cons b |>.cons_cons a).trans
      (List.sublist_append_right pre _)
  have heights := (sub.map Run.height).nodup valid.heights
  simp only [List.map_cons, List.map_nil, List.nodup_cons] at heights
  have ac : a ≠ c := fun eq => heights.1 (by simp [eq])
  have bc : b ≠ c := fun eq => heights.2.1 (by simp [eq])
  have margin (p : Run) (_ : p ∈ [a,b,c]) (r : Run) (rm : r ∈ core) : far p < r.left := by
    have bound : far p ≤ 1 := by simp [far]; split <;> omega
    exact bound.trans_lt (positive r rm)
  have conditions := valid.move_and_add_boundary_caps sub (by simp) within below far margin
  have caps : ([a,b,c].map (fun r => boundaryCap line top (far r) r)) =
      [capTowardLeft line top 0 a, capTowardRight line top 0 b, capTowardLeft line top 1 c] := by
    simp [far, ac, bc, boundaryCap, heads.1, heads.2.1, heads.2.2]
  rw [caps] at conditions
  exact conditions.perm (leftThreePortCap_perm pre middle a b c line top)

private theorem joins_of_clear {runs : List Run} {a b : Run}
    (meet : a.finish = b.start) (changes : a.forward ≠ b.forward)
    (clear : ∀ r ∈ runs, min a.height b.height < r.height → r.height < max a.height b.height →
      r.covers a.finish = false) :
    joins runs a b = true := by
  unfold joins
  rw [show (a.finish == b.start) = true from beq_iff_eq.mpr meet,
    show (a.forward != b.forward) = true from bne_iff_ne.mpr changes, Bool.true_and, Bool.true_and]
  apply List.all_eq_true.mpr
  intro r mem
  by_cases between : min a.height b.height < r.height ∧ r.height < max a.height b.height
  · simp [between, clear r mem between.1 between.2]
  · rw [decide_eq_false between]; rfl

private theorem joins_permute_append_caps {core caps result : List Run} {a b : Run}
    (perm : (core ++ caps).Perm result)
    (higher : ∀ r ∈ caps, max a.height b.height ≤ r.height)
    (old : joins core a b = true) :
    joins result a b = true := by
  have facts := old
  simp only [joins, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, List.all_eq_true] at facts
  apply joins_of_clear facts.1.1 facts.1.2
  intro r rm lo hi
  rcases List.mem_append.mp (perm.mem_iff.mpr rm) with outside | cap
  · simpa [lo, hi] using facts.2 r outside
  · exact ((higher r cap).not_gt hi).elim

private theorem adjacentPairs_threePortCaps {α : Type} (pre middle : List α) (a b c A B C : α) :
    let full := pre ++ a :: A :: B :: b :: (middle ++ [c, C])
    full.zip full.tail =
      ((pre ++ [a]).zip (pre ++ [a]).tail ++ [(a,A), (A,B), (B,b)]) ++
        (b :: (middle ++ [c])).zip (middle ++ [c]) ++ [(c,C)] := by
  dsimp only
  rw [zip_tail_at_crossing pre _ a]
  have suffix := zip_tail_at_crossing (b :: middle) [C] c
  change (pre ++ [a]).zip (pre ++ [a]).tail ++
      ([(a,A), (A,B), (B,b)] ++ (b :: (middle ++ [c, C])).zip (middle ++ [c, C])) = _
  rw [show (b :: (middle ++ [c, C])).zip (middle ++ [c, C]) =
    ((b :: (middle ++ [c])).zip (middle ++ [c])) ++ [(c,C)] by
      simpa only [List.cons_append, List.singleton_append, List.tail_cons, List.zip_cons_cons, List.zip_nil_right] using suffix]
  simp only [List.append_assoc]

set_option maxHeartbeats 500000 in
private theorem leftThreePortCap_connectors {pre middle : List Run} {a b c : Run} {line top : Nat}
    (valid : RunConditions (pre ++ a :: b :: (middle ++ [c])))
    (within : ∀ r ∈ pre ++ a :: b :: (middle ++ [c]), r.right ≤ line)
    (below : ∀ r ∈ pre ++ a :: b :: (middle ++ [c]), r.height ≤ top)
    (positive : ∀ r ∈ pre ++ a :: b :: (middle ++ [c]), 1 < r.left)
    (positiveLine : 0 < line)
    (endA : a.finish = line) (startB : b.start = line) (endC : c.finish = line)
    (heads : a.forward = true ∧ b.forward = false ∧ c.forward = true)
    (before : ∀ u v, (u,v) ∈ (pre ++ [a]).zip (pre ++ [a]).tail →
      u.finish < line ∧ v.start < line ∧ joins (pre ++ a :: b :: (middle ++ [c])) u v = true)
    (inside : ∀ u v, (u,v) ∈ (b :: (middle ++ [c])).zip (middle ++ [c]) →
      u.finish < line ∧ v.start < line ∧ joins (pre ++ a :: b :: (middle ++ [c])) u v = true) :
    let result := leftThreePortCap pre middle a b c line top
    ∀ u v, (u,v) ∈ result.zip result.tail → joins result u v = true := by
  let core := pre ++ a :: b :: (middle ++ [c])
  let move (r : Run) := r.moveRightBoundary line (boundaryPortX line top r)
  let A := capTowardLeft line top 0 a
  let B := capTowardRight line top 0 b
  let C := capTowardLeft line top 1 c
  let caps := [A, B, C]
  let result := leftThreePortCap pre middle a b c line top
  have perm : (core.map move ++ caps).Perm result := leftThreePortCap_perm pre middle a b c line top
  have am : a ∈ core := by simp [core]
  have bm : b ∈ core := by simp [core]
  have cm : c ∈ core := by simp [core]
  have portPos (r : Run) : 1 < boundaryPortX line top r := by unfold boundaryPortX; omega
  have out (r : Run) : line ≤ boundaryPortX line top r := by unfold boundaryPortX; omega
  have data (r : Run) (mem : r ∈ core) :=
    moveRightBoundary_data (List.all_eq_true.mp valid.ordered r mem) (within r mem) (out r)
  have geom (t : Run) (mem : t ∈ caps) : ∃ r ∈ core, t.height = boundaryCapHeight top r ∧ t.right = boundaryPortX line top r := by
    obtain rfl | rfl | rfl : t = A ∨ t = B ∨ t = C := by simpa [caps] using mem
    · exact ⟨a, am, rfl, by simp [A, capTowardLeft, Run.right]⟩
    · exact ⟨b, bm, rfl, by simp [B, capTowardRight, Run.right]⟩
    · exact ⟨c, cm, rfl, by simp [C, capTowardLeft, Run.right, (portPos c).le]⟩
  have high (r : Run) (mem : r ∈ core) : r.height < boundaryCapHeight top r := by
    have bound := below r mem
    unfold boundaryCapHeight
    omega
  have clearAtPort {r : Run} (rm : r ∈ core) {s : Run} (mem : s ∈ result)
      (lo : r.height < s.height) (hi : s.height < boundaryCapHeight top r) :
      s.covers (boundaryPortX line top r) = false :=
    clear_between_port_and_cap valid within below geom rm s (perm.mem_iff.mpr mem) lo hi
  have aAt : (move a).finish = boundaryPortX line top a := by simp [move, Run.moveRightBoundary, Run.reindex, endA]
  have bAt : (move b).start = boundaryPortX line top b := by simp [move, Run.moveRightBoundary, Run.reindex, startB]
  have cAt : (move c).finish = boundaryPortX line top c := by simp [move, Run.moveRightBoundary, Run.reindex, endC]
  have aDir : (move a).forward = true := (data a am).2.2.2.trans heads.1
  have bDir : (move b).forward = false := (data b bm).2.2.2.trans heads.2.1
  have cDir : (move c).forward = true := (data c cm).2.2.2.trans heads.2.2
  have ADir : A.forward = false := by simp [A, capTowardLeft, Run.forward]
  have BDir : B.forward = true := by simp [B, capTowardRight, Run.forward, (portPos b).trans_le' (Nat.zero_le 1)]
  have CDir : C.forward = false := by simp [C, capTowardLeft, Run.forward, (portPos c).not_gt]
  have joinA : joins result (move a) A = true := by
    apply joins_of_clear aAt (by simp [aDir, ADir])
    intro r mem lo hi
    change min a.height (boundaryCapHeight top a) < r.height at lo
    change r.height < max a.height (boundaryCapHeight top a) at hi
    rw [min_eq_left (high a am).le] at lo
    rw [max_eq_right (high a am).le] at hi
    rw [aAt]
    exact clearAtPort am mem lo hi
  have joinB : joins result B (move b) = true := by
    apply joins_of_clear bAt.symm (by simp [BDir, bDir])
    intro r mem lo hi
    change min (boundaryCapHeight top b) b.height < r.height at lo
    change r.height < max (boundaryCapHeight top b) b.height at hi
    rw [min_eq_right (high b bm).le] at lo
    rw [max_eq_left (high b bm).le] at hi
    exact clearAtPort bm mem lo hi
  have joinC : joins result (move c) C = true := by
    apply joins_of_clear cAt (by simp [cDir, CDir])
    intro r mem lo hi
    change min c.height (boundaryCapHeight top c) < r.height at lo
    change r.height < max c.height (boundaryCapHeight top c) at hi
    rw [min_eq_left (high c cm).le] at lo
    rw [max_eq_right (high c cm).le] at hi
    rw [cAt]
    exact clearAtPort cm mem lo hi
  have joinMiddle : joins result A B = true := by
    apply joins_of_clear rfl (by simp [ADir, BDir])
    intro r mem lo hi
    rcases List.mem_append.mp (perm.mem_iff.mpr mem) with old | cap
    · obtain ⟨s, sm, rfl⟩ := List.mem_map.mp old
      have left : (move s).left = s.left := (data s sm).1
      change (move s).covers 0 = false
      simp [Run.covers, left, (Nat.zero_lt_one.trans (positive s sm)).not_ge]
    · obtain rfl | rfl | rfl : r = A ∨ r = B ∨ r = C := by simpa [caps] using cap
      · exfalso; omega
      · exfalso; omega
      · have left : C.left = 1 := by simp [C, capTowardLeft, Run.left, (portPos c).le]
        change C.covers 0 = false
        simp [Run.covers, left]
  have keepJoins (rs : List Run) (sub : ∀ r ∈ rs, r ∈ core)
      (internal : ∀ u v, (u,v) ∈ rs.zip rs.tail → u.finish < line ∧ v.start < line ∧ joins core u v = true)
      (u v : Run) (edge : (u,v) ∈ (rs.map move).zip (rs.map move).tail) :
      joins result u v = true := by
    rw [← List.map_tail, List.zip_map] at edge
    obtain ⟨⟨p,q⟩, original, eq⟩ := List.mem_map.mp edge
    obtain ⟨pu, qv⟩ := Prod.mk.inj eq
    subst u
    subst v
    obtain ⟨pBefore, qBefore, joined⟩ := internal p q original
    have pm := sub p (List.of_mem_zip original).1
    have qm := sub q (List.mem_of_mem_tail (List.of_mem_zip original).2)
    have keep : joins (core.map move) (move p) (move q) = true := by
      rw [joins_moveRightBoundary valid _ within (fun r _ => out r) pm qm pBefore qBefore]
      exact joined
    apply joins_permute_append_caps perm _ keep
    intro t mem
    obtain ⟨r, _, height, _⟩ := geom t mem
    have pTop := below p pm
    have qTop := below q qm
    change max p.height q.height ≤ t.height
    rw [height]
    unfold boundaryCapHeight
    omega
  change ∀ u v, (u,v) ∈ result.zip result.tail → joins result u v = true
  intro u v edge
  have eq : result.zip result.tail =
      ((((pre.map move ++ [move a]).zip (pre.map move ++ [move a]).tail) ++
        [(move a,A), (A,B), (B,move b)]) ++
        ((move b :: (middle.map move ++ [move c])).zip (middle.map move ++ [move c]))) ++ [(move c,C)] :=
    adjacentPairs_threePortCaps (pre.map move) (middle.map move) (move a) (move b) (move c) A B C
  rw [eq] at edge
  rcases List.mem_append.mp edge with earlier | last
  · rcases List.mem_append.mp earlier with first | mid
    · rcases List.mem_append.mp first with beginning | added
      · apply keepJoins (pre ++ [a]) (fun r mem => by
          simp only [core, List.mem_append, List.mem_cons] at mem ⊢
          tauto) before u v
        simpa only [List.map_append, List.map_singleton] using beginning
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at added
        rcases added with eq | eq | eq <;> cases eq
        · exact joinA
        · exact joinMiddle
        · exact joinB
    · apply keepJoins (b :: (middle ++ [c])) (fun r mem => List.mem_append_right _ (List.mem_cons_of_mem _ mem))
        inside u v
      simpa only [List.map_cons, List.map_append, List.map_nil, List.tail_cons] using mid
  · obtain eq := List.mem_singleton.mp last
    cases eq
    exact joinC

private theorem moveRightBoundary_eq_self_of_lt {r : Run} {line new : Nat}
    (ordered : r.wellOrdered = true) (before : r.right < line) (outward : line ≤ new) :
    r.moveRightBoundary line new = r := by
  have start := (le_max_left r.start r.finish).trans_lt before
  have finish := (le_max_right r.start r.finish).trans_lt before
  have marks := (moveRightBoundary_data ordered before.le outward).2.2.1
  change ⟨(if r.start = line then new else r.start), (if r.finish = line then new else r.finish),
    r.height, (r.moveRightBoundary line new).marks⟩ = r
  rw [ite_eq_right start.ne, ite_eq_right finish.ne, marks]

set_option maxHeartbeats 550000 in
/-- Close three right-boundary ports of a clipped path. The first two
ports are linked by caps and the third receives a terminal cap, leaving
all previously retained stations distinct. -/
private theorem check_leftThreePortCap {pre middle : List Run} {a b c : Run} {line top : Nat}
    (valid : RunConditions (pre ++ a :: b :: (middle ++ [c])))
    (within : ∀ r ∈ pre ++ a :: b :: (middle ++ [c]), r.right ≤ line)
    (below : ∀ r ∈ pre ++ a :: b :: (middle ++ [c]), r.height ≤ top)
    (positive : ∀ r ∈ pre ++ a :: b :: (middle ++ [c]), 1 < r.left)
    (apart : ∀ r ∈ pre ++ middle, r.right < line)
    (positiveLine : 0 < line)
    (endA : a.finish = line) (startB : b.start = line) (endC : c.finish = line)
    (heads : a.forward = true ∧ b.forward = false ∧ c.forward = true)
    (begins : (((pre ++ [a]).head?.map Run.forward).getD false) = true)
    (before : ∀ u v, (u,v) ∈ (pre ++ [a]).zip (pre ++ [a]).tail →
      u.finish < line ∧ v.start < line ∧ joins (pre ++ a :: b :: (middle ++ [c])) u v = true)
    (inside : ∀ u v, (u,v) ∈ (b :: (middle ++ [c])).zip (middle ++ [c]) →
      u.finish < line ∧ v.start < line ∧ joins (pre ++ a :: b :: (middle ++ [c])) u v = true)
    (stations : ((stationAbscissas (pre ++ a :: b :: (middle ++ [c]))).filter (· != line)).Nodup)
    (clear : ∀ r ∈ pre ++ a :: b :: (middle ++ [c]), ∀ m ∈ r.marks,
      m.1 ∉ (stationAbscissas (pre ++ a :: b :: (middle ++ [c]))).filter (· != line)) :
    check (leftThreePortCap pre middle a b c line top) = true := by
  let core := pre ++ a :: b :: (middle ++ [c])
  let move (r : Run) := r.moveRightBoundary line (boundaryPortX line top r)
  let A := capTowardLeft line top 0 a
  let B := capTowardRight line top 0 b
  let C := capTowardLeft line top 1 c
  let caps := [A, B, C]
  let result := leftThreePortCap pre middle a b c line top
  let init := (pre.head?.map Run.start).getD a.start
  let inherited := init :: (pre.map Run.finish ++ b.finish :: middle.map Run.finish)
  let newStations := [boundaryPortX line top a, 0, boundaryPortX line top b, boundaryPortX line top c, 1]
  have perm : (core.map move ++ caps).Perm result := leftThreePortCap_perm pre middle a b c line top
  have am : a ∈ core := by simp [core]
  have bm : b ∈ core := by simp [core]
  have cm : c ∈ core := by simp [core]
  have out (r : Run) : line ≤ boundaryPortX line top r := by unfold boundaryPortX; omega
  have pos (r : Run) : 1 < boundaryPortX line top r := by unfold boundaryPortX; omega
  have ordered (r : Run) (mem : r ∈ core) := List.all_eq_true.mp valid.ordered r mem
  have data (r : Run) (mem : r ∈ core) :=
    moveRightBoundary_data (ordered r mem) (within r mem) (out r)
  have aStart : a.start < line := endA ▸ of_decide_eq_true heads.1
  have bFinish : b.finish < line := by
    have backward : b.finish ≤ b.start := Nat.le_of_not_gt (of_decide_eq_false heads.2.1)
    rw [← startB]
    exact lt_of_le_of_ne backward (b.start_ne_finish (ordered b bm)).symm
  have initBefore : init < line := by
    cases pre with
    | nil => exact aStart
    | cons r rest =>
      exact (le_max_left _ _).trans_lt (apart r (List.mem_append_left _ List.mem_cons_self))
  have preBounds (r : Run) (mem : r ∈ pre) : r.finish < line :=
    (le_max_right _ _).trans_lt (apart r (List.mem_append_left _ mem))
  have midBounds (r : Run) (mem : r ∈ middle) : r.finish < line :=
    (le_max_right _ _).trans_lt (apart r (List.mem_append_right _ mem))
  have preMap : pre.map move = pre := by
    conv_rhs => rw [← List.map_id pre]
    apply List.map_congr_left
    intro r mem
    exact moveRightBoundary_eq_self_of_lt (ordered r (List.mem_append_left _ mem))
      (apart r (List.mem_append_left _ mem)) (out r)
  have midMap : middle.map move = middle := by
    conv_rhs => rw [← List.map_id middle]
    apply List.map_congr_left
    intro r mem
    have orig : r ∈ core := by simp [core, mem]
    exact moveRightBoundary_eq_self_of_lt (ordered r orig) (apart r (List.mem_append_right _ mem)) (out r)
  have aStart' : (move a).start = a.start := by simp [move, Run.moveRightBoundary, Run.reindex, aStart.ne]
  have bFinish' : (move b).finish = b.finish := by simp [move, Run.moveRightBoundary, Run.reindex, bFinish.ne]
  have oldStations : stationAbscissas core =
      init :: (pre.map Run.finish ++ [line, b.finish] ++ middle.map Run.finish ++ [line]) := by
    cases pre <;> simp [stationAbscissas, core, init, endA, endC, List.append_assoc]
  have oldFiltered : (stationAbscissas core).filter (· != line) = inherited := by
    have allPre : (pre.map Run.finish).filter (· != line) = pre.map Run.finish :=
      List.filter_eq_self.mpr (by
        intro x mem
        obtain ⟨r, rm, rfl⟩ := List.mem_map.mp mem
        simp [(preBounds r rm).ne])
    have allMid : (middle.map Run.finish).filter (· != line) = middle.map Run.finish :=
      List.filter_eq_self.mpr (by
        intro x mem
        obtain ⟨r, rm, rfl⟩ := List.mem_map.mp mem
        simp [(midBounds r rm).ne])
    rw [oldStations]
    simp [inherited, List.filter_append, allPre, allMid, initBefore.ne, bFinish.ne]
  have resultRun : result = pre ++ move a :: A :: B :: move b :: (middle ++ [move c, C]) := by
    change pre.map move ++ move a :: A :: B :: move b :: (middle.map move ++ [move c, C]) = _
    rw [preMap, midMap]
  have resultStations : stationAbscissas result =
      init :: (pre.map Run.finish ++ [boundaryPortX line top a, 0, boundaryPortX line top b] ++
        b.finish :: (middle.map Run.finish ++ [boundaryPortX line top c, 1])) := by
    rw [resultRun]
    cases pre <;> simp [stationAbscissas, init, move, Run.moveRightBoundary, Run.reindex, A, B, C,
      capTowardLeft, capTowardRight, endA, endC, aStart.ne, bFinish.ne, List.append_assoc]
  have stationPerm : (stationAbscissas result).Perm (inherited ++ newStations) := by
    let first := init :: pre.map Run.finish
    let middleStations := b.finish :: middle.map Run.finish
    let insert := [boundaryPortX line top a, 0, boundaryPortX line top b]
    let finishStations := [boundaryPortX line top c, 1]
    have swap : (insert ++ middleStations).Perm (middleStations ++ insert) := List.perm_append_comm
    rw [resultStations]
    simpa [first, middleStations, insert, finishStations, inherited, newStations, List.append_assoc] using
      (swap.append_right finishStations).append_left first
  have inheritedBounds (x : Nat) (mem : x ∈ inherited) : 1 < x ∧ x < line := by
    simp only [inherited, List.mem_cons, List.mem_append] at mem
    rcases mem with rfl | prev | rfl | later
    · refine ⟨?_, initBefore⟩
      cases pre with
      | nil => exact (positive a am).trans_le (min_le_left _ _)
      | cons r rest => exact (positive r (by simp)).trans_le (min_le_left _ _)
    · obtain ⟨r, rm, rfl⟩ := List.mem_map.mp prev
      exact ⟨(positive r (List.mem_append_left _ rm)).trans_le (min_le_right _ _), preBounds r rm⟩
    · exact ⟨(positive b bm).trans_le (min_le_right _ _), bFinish⟩
    · obtain ⟨r, rm, rfl⟩ := List.mem_map.mp later
      exact ⟨(positive r (by simp [rm])).trans_le (min_le_right _ _), midBounds r rm⟩
  have capDistinct : newStations.Nodup := by
    have sub : [a,b,c].Sublist core := by
      exact ((List.sublist_append_right middle [c]).cons_cons b |>.cons_cons a).trans
        (List.sublist_append_right pre _)
    have nd := (sub.map Run.height).nodup valid.heights
    have eq (r s : Run) (rm : r ∈ core) (sm : s ∈ core) :
        boundaryPortX line top r = boundaryPortX line top s ↔ r.height = s.height := by
      have hr := below r rm
      have hs := below s sm
      unfold boundaryPortX
      omega
    have diffZero (r : Run) : boundaryPortX line top r ≠ 0 := (Nat.zero_lt_one.trans (pos r)).ne.symm
    have diffOne (r : Run) : boundaryPortX line top r ≠ 1 := (pos r).ne.symm
    have notZero (r : Run) : 0 ≠ boundaryPortX line top r := (diffZero r).symm
    simpa [newStations, diffZero, diffOne, notZero, eq a b am bm, eq a c am cm, eq b c bm cm] using nd
  have newBounds (x : Nat) (mem : x ∈ newStations) : x = 0 ∨ x = 1 ∨ line ≤ x := by
    simp only [newStations, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl
    · exact Or.inr (Or.inr (out a))
    · exact Or.inl rfl
    · exact Or.inr (Or.inr (out b))
    · exact Or.inr (Or.inr (out c))
    · exact Or.inr (Or.inl rfl)
  have path : RunConnections result := by
    refine ⟨stationPerm.nodup_iff.mpr ?_, leftThreePortCap_connectors valid within below positive positiveLine
      endA startB endC heads before inside, ?_⟩
    · apply List.nodup_append.mpr
      refine ⟨oldFiltered ▸ stations, capDistinct, ?_⟩
      intro x xm y ym
      have xSpan := inheritedBounds x xm
      have ySpan := newBounds y ym
      omega
    · intro r mem m mark atStation
      have atNew := stationPerm.mem_iff.mp atStation
      rcases List.mem_append.mp (perm.mem_iff.mpr mem) with old | cap
      · obtain ⟨s, sm, rfl⟩ := List.mem_map.mp old
        have ms : m ∈ s.marks := (data s sm).2.2.1 ▸ mark
        rcases List.mem_append.mp atNew with original | added
        · exact clear s sm m ms (oldFiltered.symm ▸ original)
        · obtain ⟨lo, hi⟩ := s.mark_inside (ordered s sm) ms
          have mPositive := (positive s sm).trans lo
          have mInside := hi.trans_le (within s sm)
          have spans := newBounds m.1 added
          omega
      · have noMarks : r.marks = [] := by
          simp only [caps, List.mem_cons, List.not_mem_nil, or_false] at cap
          rcases cap with rfl | rfl | rfl <;> rfl
        simp [noMarks] at mark
  apply path.check (leftThreePortCap_data valid within below positive heads)
  rw [resultRun]
  cases pre
  · change (move a).forward = true
    rw [(data a am).2.2.2]
    simpa using begins
  · simpa using begins
private theorem first_mem_of_adjacent_snoc {α : Type} {xs : List α} {last u v : α}
    (edge : (u,v) ∈ (xs ++ [last]).zip (xs ++ [last]).tail) : u ∈ xs := by
  induction xs with
  | nil => simp at edge
  | cons p rest ih =>
    cases rest with
    | nil =>
      simp only [List.cons_append, List.nil_append, List.tail_cons, List.zip_cons_cons, List.zip_nil_right,
        List.mem_singleton, Prod.mk.injEq] at edge
      exact List.mem_singleton.mpr edge.1
    | cons q rest =>
      have first : (u,v) = (p,q) ∨ (u,v) ∈ ((q :: rest) ++ [last]).zip ((q :: rest) ++ [last]).tail := by
        simpa only [List.cons_append, List.tail_cons, List.zip_cons_cons, List.mem_cons] using edge
      exact first.elim (fun eq => List.mem_cons.mpr (Or.inl (congrArg Prod.fst eq)))
        (fun later => List.mem_cons_of_mem _ (ih later))


private theorem clipped_at_right_boundary {r : Run} {line : Nat}
    (crossing : r.left < line ∧ line < r.right) :
    let cut := r.clipped 0 line
    cut.left = r.left ∧ cut.right = line ∧ cut.forward = r.forward := by
  have positive : max 0 r.left < min line r.right := by simp [min_eq_left crossing.2.le, crossing.1]
  simpa only [Nat.zero_max, min_eq_left crossing.2.le] using r.clipped_bounds positive

private theorem slice_left_of_retained_runs {runs : List Run} {line : Nat}
    (ordered : runs.all Run.wellOrdered = true) (bounds : ∀ r ∈ runs, r.right ≤ line) :
    slice runs 0 line = runs := by
  have keep : runs.filter (fun r : Run => max 0 r.left < min line r.right) = runs := by
    apply List.filter_eq_self.mpr
    intro r mem
    have width : r.left < r.right := by
      have different := r.start_ne_finish (List.all_eq_true.mp ordered r mem)
      unfold Run.left Run.right
      omega
    simp [min_eq_right (bounds r mem), width]
  unfold slice
  rw [keep]
  conv_rhs => rw [← List.map_id runs]
  exact List.map_congr_left (fun r mem =>
    r.clipped_eq_self_of_bounds (List.all_eq_true.mp ordered r mem) ⟨Nat.zero_le _, bounds r mem⟩)

private theorem slice_left_of_outside_runs {runs : List Run} {line : Nat}
    (apart : ∀ r ∈ runs, line < r.left) :
    slice runs 0 line = [] := by
  have reject : runs.filter (fun r : Run => max 0 r.left < min line r.right) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro r mem
    have lt := apart r mem
    simp only [Nat.zero_max, decide_eq_true_eq]
    exact fun overlap => lt.not_ge (overlap.le.trans (min_le_left _ _))
  rw [slice, reject, List.map_nil]

set_option maxHeartbeats 590000 in
/-- The left pieces at a three-crossing separator admit a checked capped
drawing when the original traversal enters on the left. The two ports
bounding the deleted right excursion are joined by two enclosing runs,
and the last port is followed by a third cap. -/
theorem check_leftThreePortCap_of_three_crossings
    {pre firstMiddle secondMiddle post : List Run} {a b c : Run} {line top : Nat}
    (checked : check (pre ++ a :: (firstMiddle ++ b :: (secondMiddle ++ c :: post))) = true)
    (separator : IsSeparator (pre ++ a :: (firstMiddle ++ b :: (secondMiddle ++ c :: post))) line)
    (positive : ∀ r ∈ pre ++ a :: (firstMiddle ++ b :: (secondMiddle ++ c :: post)), 1 < r.left)
    (bound : ∀ r ∈ pre ++ a :: (firstMiddle ++ b :: (secondMiddle ++ c :: post)), r.height ≤ top)
    (aCross : a.left < line ∧ line < a.right)
    (bCross : b.left < line ∧ line < b.right)
    (cCross : c.left < line ∧ line < c.right)
    (heads : a.forward = true ∧ b.forward = false ∧ c.forward = true)
    (leftRuns : ∀ r ∈ pre ++ secondMiddle, r.right < line)
    (rightRuns : ∀ r ∈ firstMiddle ++ post, line < r.left) :
    check (leftThreePortCap pre secondMiddle (a.clipped 0 line) (b.clipped 0 line) (c.clipped 0 line) line top) = true := by
  let full := pre ++ a :: (firstMiddle ++ b :: (secondMiddle ++ c :: post))
  let clip (r : Run) := r.clipped 0 line
  let core := pre ++ clip a :: clip b :: (secondMiddle ++ [clip c])
  have ord := ordered_of_check checked
  have path := RunConnections.of_check checked
  have conditions := RunConditions.of_check checked
  have am : a ∈ full := by simp [full]
  have bm : b ∈ full := by simp [full]
  have cm : c ∈ full := by simp [full]
  have positiveLine := (Nat.zero_lt_one.trans (positive a am)).trans aCross.1
  have earlier (r : Run) (mem : r ∈ pre ++ secondMiddle) : r ∈ full := by
    simp only [full, List.mem_cons, List.mem_append] at mem ⊢
    tauto
  have preserved (r : Run) (mem : r ∈ pre ++ secondMiddle) : clip r = r :=
    r.clipped_eq_self_of_bounds (List.all_eq_true.mp ord r (earlier r mem)) ⟨Nat.zero_le _, (leftRuns r mem).le⟩
  have kept (r : Run) (mem : r ∈ pre ++ secondMiddle) : max 0 r.left < min line r.right := by
    have ordered := List.all_eq_true.mp ord r (earlier r mem)
    have ne := r.start_ne_finish ordered
    rw [Nat.zero_max, min_eq_right (leftRuns r mem).le]
    unfold Run.left Run.right
    omega
  have clipped (r : Run) (cross : r.left < line ∧ line < r.right) :
      max 0 r.left < min line r.right := by simp [min_eq_left cross.2.le, cross.1]
  have preKept : slice pre 0 line = pre :=
    slice_left_of_retained_runs (List.all_eq_true.mpr (fun r mem => List.all_eq_true.mp ord r
      (earlier r (List.mem_append_left _ mem)))) (fun r mem => (leftRuns r (List.mem_append_left _ mem)).le)
  have midKept : slice secondMiddle 0 line = secondMiddle :=
    slice_left_of_retained_runs (List.all_eq_true.mpr (fun r mem => List.all_eq_true.mp ord r
      (earlier r (List.mem_append_right _ mem)))) (fun r mem => (leftRuns r (List.mem_append_right _ mem)).le)
  have firstGone : slice firstMiddle 0 line = [] :=
    slice_left_of_outside_runs (fun r mem => rightRuns r (List.mem_append_left _ mem))
  have lastGone : slice post 0 line = [] :=
    slice_left_of_outside_runs (fun r mem => rightRuns r (List.mem_append_right _ mem))
  have sliceAppend (xs ys : List Run) : slice (xs ++ ys) 0 line = slice xs 0 line ++ slice ys 0 line := by
    simp [slice]
  have sliceCons (r : Run) (ys : List Run) (keep : max 0 r.left < min line r.right) :
      slice (r :: ys) 0 line = clip r :: slice ys 0 line := by
    simp only [slice, List.filter_cons, decide_eq_true keep, ite_true, List.map_cons, clip]
  have sliced : slice full 0 line = core := by
    unfold full
    rw [sliceAppend, preKept, sliceCons _ _ (clipped a aCross), sliceAppend, firstGone,
      List.nil_append, sliceCons _ _ (clipped b bCross), sliceAppend, midKept,
      sliceCons _ _ (clipped c cCross), lastGone]
  have slicedValid : RunConditions core := sliced ▸ conditions.slice
    (fun _ _ _ _ _ span => Nat.not_lt_zero _ span.1) separator
  have aData := clipped_at_right_boundary aCross
  have bData := clipped_at_right_boundary bCross
  have cData := clipped_at_right_boundary cCross
  have endA : (clip a).finish = line := by simp [clip, Run.clipped, heads.1, min_eq_left aCross.2.le]
  have startB : (clip b).start = line := by simp [clip, Run.clipped, heads.2.1, min_eq_left bCross.2.le]
  have endC : (clip c).finish = line := by simp [clip, Run.clipped, heads.2.2, min_eq_left cCross.2.le]
  have startA : (clip a).start = a.start := by
    have dir := of_decide_eq_true heads.1
    simp [clip, Run.clipped, heads.1, Run.left, min_eq_left dir.le]
  have endB : (clip b).finish = b.finish := by
    have dir := Nat.le_of_not_gt (of_decide_eq_false heads.2.1)
    simp [clip, Run.clipped, heads.2.1, Run.left, min_eq_right dir]
  have beforeRead : (pre ++ [a]).map clip = pre ++ [clip a] := by
    have old : pre.map clip = pre := by
      conv_rhs => rw [← List.map_id pre]
      exact List.map_congr_left (fun r mem => preserved r (List.mem_append_left _ mem))
    simp [List.map_append, old]
  have insideRead : (b :: (secondMiddle ++ [c])).map clip = clip b :: (secondMiddle ++ [clip c]) := by
    have old : secondMiddle.map clip = secondMiddle := by
      conv_rhs => rw [← List.map_id secondMiddle]
      exact List.map_congr_left (fun r mem => preserved r (List.mem_append_right _ mem))
    simp [List.map_append, old]
  have connected (rs : List Run)
      (oldEdge : ∀ u v, (u,v) ∈ rs.zip rs.tail → (u,v) ∈ full.zip full.tail)
      (leftEdge : ∀ u v, (u,v) ∈ rs.zip rs.tail → u.finish < line)
      (retained : ∀ r ∈ rs, max 0 r.left < min line r.right)
      (u v : Run) (edge : (u,v) ∈ (rs.map clip).zip (rs.map clip).tail) :
      u.finish < line ∧ v.start < line ∧ joins core u v = true := by
    rw [← List.map_tail, List.zip_map] at edge
    obtain ⟨⟨s,t⟩, st, eq⟩ := List.mem_map.mp edge
    obtain ⟨su, tv⟩ := Prod.mk.inj eq
    subst u
    subst v
    have member := oldEdge s t st
    have left := leftEdge s t st
    have new := joins_slice_of_positive checked member (Nat.zero_le _) left.le
      (retained s (List.of_mem_zip st).1) (retained t (List.mem_of_mem_tail (List.of_mem_zip st).2))
    have visible := new
    simp only [joins, Bool.and_eq_true, beq_iff_eq] at visible
    have endSame : (clip s).finish = s.finish := by
      unfold clip Run.clipped
      cases direction : s.forward
      · simp [Run.left, min_eq_right (Nat.le_of_not_gt (of_decide_eq_false direction))]
      · simp [Run.right, max_eq_right (Nat.le_of_lt (of_decide_eq_true direction)), min_eq_right left.le]
    refine ⟨endSame ▸ left, visible.1.1 ▸ (endSame ▸ left), sliced ▸ new⟩
  have beforeEdges u v (edge : (u,v) ∈ (pre ++ [a]).zip (pre ++ [a]).tail) :
      (u,v) ∈ full.zip full.tail := by
    rw [show full = pre ++ a :: (firstMiddle ++ b :: (secondMiddle ++ c :: post)) from rfl,
      zip_tail_at_crossing]
    exact List.mem_append_left _ edge
  have insideEdges u v (edge : (u,v) ∈ (b :: (secondMiddle ++ [c])).zip (secondMiddle ++ [c])) :
      (u,v) ∈ full.zip full.tail := by
    have split :
        full = (pre ++ a :: firstMiddle) ++ b :: (secondMiddle ++ c :: post) := by simp [full, List.append_assoc]
    have tailEdges : (u,v) ∈ (b :: (secondMiddle ++ c :: post)).zip (secondMiddle ++ c :: post) := by
      have splitTail := zip_tail_at_crossing (b :: secondMiddle) post c
      simp only [List.cons_append, List.tail_cons] at splitTail
      rw [splitTail]
      exact List.mem_append_left _ edge
    rw [split, zip_tail_at_crossing]
    exact List.mem_append_right _ tailEdges
  have aIsLeft (u v : Run) (edge : (u,v) ∈ (pre ++ [a]).zip (pre ++ [a]).tail) : u.finish < line :=
    (le_max_right _ _).trans_lt (leftRuns u (List.mem_append_left _ (first_mem_of_adjacent_snoc edge)))
  have bIsLeft (u v : Run) (edge : (u,v) ∈ (b :: (secondMiddle ++ [c])).zip (secondMiddle ++ [c])) :
      u.finish < line := by
    have edge : (u,v) ∈ ((b :: secondMiddle) ++ [c]).zip ((b :: secondMiddle) ++ [c]).tail := edge
    rcases List.mem_cons.mp (first_mem_of_adjacent_snoc edge) with rfl | stay
    · have dir := Nat.le_of_not_gt (of_decide_eq_false heads.2.1)
      simpa [Run.left, min_eq_right dir] using bCross.1
    · exact (le_max_right _ _).trans_lt (leftRuns u (List.mem_append_right _ stay))
  have beforeRetained (r : Run) (mem : r ∈ pre ++ [a]) : max 0 r.left < min line r.right := by
    rcases List.mem_append.mp mem with old | only
    · exact kept r (List.mem_append_left _ old)
    · have same := List.mem_singleton.mp only
      subst r
      exact clipped a aCross
  have insideRetained (r : Run) (mem : r ∈ b :: (secondMiddle ++ [c])) : max 0 r.left < min line r.right := by
    rcases List.mem_cons.mp mem with same | later
    · subst r
      exact clipped b bCross
    · rcases List.mem_append.mp later with old | only
      · exact kept r (List.mem_append_right _ old)
      · have same := List.mem_singleton.mp only
        subst r
        exact clipped c cCross
  have oldCore :
      ((stationAbscissas core).filter (· != line)).Sublist (stationAbscissas full) := by
    let init := (pre.head?.map Run.start).getD a.start
    have coreStations : stationAbscissas core =
        init :: (pre.map Run.finish ++ [line, b.finish] ++ secondMiddle.map Run.finish ++ [line]) := by
      cases pre <;> simp [stationAbscissas, core, init, endA, endB, endC, startA, List.append_assoc]
    have fullStations : stationAbscissas full =
        init :: (pre.map Run.finish ++ a.finish :: (firstMiddle.map Run.finish ++
          b.finish :: (secondMiddle.map Run.finish ++ c.finish :: post.map Run.finish))) := by
      cases pre <;> simp [stationAbscissas, full, init]
    let selected := init :: (pre.map Run.finish ++ b.finish :: secondMiddle.map Run.finish)
    have chosen : (stationAbscissas core).filter (· != line) = selected.filter (· != line) := by
      rw [coreStations]
      simp [selected, List.filter_cons, List.filter_append]
    rw [chosen, fullStations]
    apply List.filter_sublist.trans
    apply List.Sublist.cons_cons
    apply List.Sublist.append (List.Sublist.refl _)
    apply List.Sublist.cons
    apply (List.Sublist.cons_cons b.finish (List.sublist_append_left _ _)).trans
    exact List.sublist_append_right _ _
  have oldStations := oldCore.nodup path.stations
  have noMarks (r : Run) (rm : r ∈ core) (m : Mark) (mm : m ∈ r.marks) :
      m.1 ∉ (stationAbscissas core).filter (· != line) := by
    rw [← sliced] at rm
    obtain ⟨s, sm, _, rfl⟩ := mem_slice.mp rm
    rw [Run.clipped_marks, List.mem_filter] at mm
    have mark : m ∈ s.marks := mm.1
    exact fun station => path.marks s sm m mark (oldCore.subset station)
  have starts : (((pre ++ [clip a]).head?.map Run.forward).getD false) = true := by
    cases pre with
    | nil => simpa using (aData.2.2.trans heads.1)
    | cons p rest =>
      have simple := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp checked).1).1
      simp only [simpleCenterline, Bool.and_eq_true] at simple
      exact simple.1.1.1.1.1.2
  have bounds (r : Run) (rm : r ∈ core) : r.right ≤ line := by
    rw [← sliced] at rm
    obtain ⟨s, _, pos, rfl⟩ := mem_slice.mp rm
    rw [(s.clipped_bounds pos).2.1]
    exact min_le_left _ _
  have below (r : Run) (rm : r ∈ core) : r.height ≤ top := by
    rw [← sliced] at rm
    obtain ⟨s, sm, _, rfl⟩ := mem_slice.mp rm
    simpa only [Run.clipped_height] using bound s sm
  have pos (r : Run) (rm : r ∈ core) : 1 < r.left := by
    rw [← sliced] at rm
    obtain ⟨s, sm, kept, rfl⟩ := mem_slice.mp rm
    simpa [(s.clipped_bounds kept).1] using positive s sm
  exact check_leftThreePortCap slicedValid bounds below pos leftRuns positiveLine endA startB endC
    ⟨aData.2.2.trans heads.1, bData.2.2.trans heads.2.1, cData.2.2.trans heads.2.2⟩ starts
    (fun u v edge => connected _ beforeEdges aIsLeft beforeRetained u v (beforeRead.symm ▸ edge))
    (fun u v edge => connected _ insideEdges bIsLeft insideRetained u v (insideRead.symm ▸ edge))
    oldStations noMarks

/-- The word records exactly one ray letter for each run mark. -/
theorem word_ray_count (runs : List Run) :
    (word runs).countP Junction.switchWalls = (runs.map (fun r => r.marks.length)).sum := by
  have marks (ms : List Mark) :
      (ms.map (fun m => if m.2 = Ray.north then Junction.north else .south)).countP Junction.switchWalls =
        ms.length := by
    induction ms with
    | nil => rfl
    | cons m ms ih =>
      obtain ⟨x, ray⟩ := m
      have label : (if ray = Ray.north then Junction.north else .south).switchWalls = true := by
        cases ray <;> rfl
      simp only [List.map_cons, List.countP_cons, label, ite_true, ih, List.length_cons]
  induction runs with
  | nil => rfl
  | cons r tail ih =>
    cases tail with
    | nil =>
      simpa only [word, List.append_nil, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
        using marks r.marks
    | cons q qs =>
      have turn : (if q.height < r.height then Junction.east else .west).switchWalls = false := by
        split <;> rfl
      change ((r.marks.map (fun m : Mark => if m.2 = Ray.north then Junction.north else .south)) ++
        [if q.height < r.height then Junction.east else Junction.west] ++ word (q :: qs)).countP Junction.switchWalls = _
      simp only [List.countP_append, marks, List.countP_cons, turn, Bool.false_eq_true, ite_false,
        List.countP_nil, Nat.add_zero, ih, List.map_cons, List.sum_cons]

/-- Clipping at a separator removes the ray of a crossing run. -/
theorem clipped_mark_count_decreases {runs : List Run} {line : Nat} {r : Run}
    (separator : IsSeparator runs line) (mem : r ∈ runs) (cross : r.left < line ∧ line < r.right) :
    (r.clipped 0 line).marks.length + 1 ≤ r.marks.length := by
  obtain ⟨ray, atLine⟩ := markAt_of_separator_crossing separator mem cross
  obtain ⟨pre, post, split⟩ := List.append_of_mem atLine
  rw [Run.clipped_marks, split, List.filter_append, List.length_append, List.length_append, List.filter_cons,
    show ((0 < (line, ray).1) && ((line, ray).1 < line)) = false by simp]
  simp only [Bool.false_eq_true, ite_false, List.length_cons]
  let keep (m : Mark) := decide (0 < m.1) && decide (m.1 < line)
  change (pre.filter keep).length + (post.filter keep).length + 1 ≤ pre.length + (post.length + 1)
  have left := List.length_filter_le keep pre
  have right := List.length_filter_le keep post
  omega

/-- Three-ray caps add at most three runs while removing all three
boundary rays, so the capped word is shorter in the size induction. -/
theorem leftThreePortCap_size_of_three_crossings
    {pre firstMiddle secondMiddle post : List Run} {a b c : Run} {line top : Nat}
    (checked : check (pre ++ a :: (firstMiddle ++ b :: (secondMiddle ++ c :: post))) = true)
    (separator : IsSeparator (pre ++ a :: (firstMiddle ++ b :: (secondMiddle ++ c :: post))) line)
    (aCross : a.left < line ∧ line < a.right)
    (bCross : b.left < line ∧ line < b.right)
    (cCross : c.left < line ∧ line < c.right)
    (leftRuns : ∀ r ∈ pre ++ secondMiddle, r.right < line) :
    let full := pre ++ a :: (firstMiddle ++ b :: (secondMiddle ++ c :: post))
    let capped := leftThreePortCap pre secondMiddle (a.clipped 0 line) (b.clipped 0 line) (c.clipped 0 line) line top
    (word capped).length ≤ (word full).length ∧
      (word capped).countP Junction.switchWalls + 3 ≤ (word full).countP Junction.switchWalls := by
  let full := pre ++ a :: (firstMiddle ++ b :: (secondMiddle ++ c :: post))
  let clip (r : Run) := r.clipped 0 line
  let move (r : Run) := r.moveRightBoundary line (boundaryPortX line top r)
  let A := capTowardLeft line top 0 (clip a)
  let B := capTowardRight line top 0 (clip b)
  let C := capTowardLeft line top 1 (clip c)
  let capped := leftThreePortCap pre secondMiddle (clip a) (clip b) (clip c) line top
  have shape : capped = pre.map move ++ move (clip a) :: A :: B :: move (clip b) ::
      (secondMiddle.map move ++ [move (clip c), C]) := rfl
  have am : a ∈ full := by simp [full]
  have bm : b ∈ full := by simp [full]
  have cm : c ∈ full := by simp [full]
  have aCount := clipped_mark_count_decreases separator am aCross
  have bCount := clipped_mark_count_decreases separator bm bCross
  have cCount := clipped_mark_count_decreases separator cm cCross
  have earlier (r : Run) (mem : r ∈ pre ++ secondMiddle) : r ∈ full := by
    simp only [full, List.mem_cons, List.mem_append] at mem ⊢
    tauto
  have keeps (rs : List Run) (mem : ∀ r ∈ rs, r ∈ pre ++ secondMiddle) (f : List Mark → Nat) :
      (rs.map move).map (fun r => f r.marks) = rs.map (fun r => f r.marks) := by
    rw [List.map_map]
    apply List.map_congr_left
    intro r rm
    have markerBound (m : Mark) (mark : m ∈ r.marks) : m.1 < line :=
      (r.mark_inside (List.all_eq_true.mp (ordered_of_check checked) r (earlier r (mem r rm))) mark).2.trans
        (leftRuns r (mem r rm))
    change f (move r).marks = f r.marks
    rw [moveRightBoundary_marks_of_below markerBound]
  have clipKeeps (r : Run) : (move (clip r)).marks = (clip r).marks := by
    apply moveRightBoundary_marks_of_below
    intro m mem
    change m ∈ (r.clipped 0 line).marks at mem
    rw [Run.clipped_marks, List.mem_filter] at mem
    exact of_decide_eq_true (Bool.and_eq_true_iff.mp mem.2).2
  have preKeeps (f : List Mark → Nat) := keeps pre (fun r mem => List.mem_append_left _ mem) f
  have midKeeps (f : List Mark → Nat) := keeps secondMiddle (fun r mem => List.mem_append_right _ mem) f
  have fullMarks : (word full).countP Junction.switchWalls =
      (pre.map (fun r => r.marks.length)).sum + a.marks.length +
        (firstMiddle.map (fun r => r.marks.length)).sum + b.marks.length +
        (secondMiddle.map (fun r => r.marks.length)).sum + c.marks.length +
        (post.map (fun r => r.marks.length)).sum := by
    rw [word_ray_count]
    simp only [full, List.map_append, List.map_cons, List.sum_append, List.sum_cons]
    omega
  have cappedMarks : (word capped).countP Junction.switchWalls =
      (pre.map (fun r => r.marks.length)).sum + (clip a).marks.length + (clip b).marks.length +
        (secondMiddle.map (fun r => r.marks.length)).sum + (clip c).marks.length := by
    rw [word_ray_count, shape]
    simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons, List.map_nil, List.sum_nil,
      preKeeps List.length, midKeeps List.length, clipKeeps]
    change _ + (_ + (0 + (0 + (_ + (_ + (_ + (0 + 0))))))) = _
    omega
  have fullSize := word_length_from_run_sizes (runs := full) (by simp [full])
  have cappedSize := word_length_from_run_sizes (runs := capped) (by rw [shape]; simp)
  rw [shape] at cappedSize
  simp only [full, List.map_append, List.map_cons, List.sum_append, List.sum_cons] at fullSize
  change (word full).length + 1 = _ at fullSize
  simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons, List.map_nil, List.sum_nil,
    preKeeps (fun ms => ms.length + 1), midKeeps (fun ms => ms.length + 1), clipKeeps] at cappedSize
  have many : (word capped).length ≤ (word full).length := by
    change (word (pre.map move ++ move (clip a) :: A :: B :: move (clip b) ::
      (secondMiddle.map move ++ [move (clip c), C]))).length + 1 = _ at cappedSize
    rw [← shape] at cappedSize
    dsimp only [A, B, C, capTowardLeft, capTowardRight] at cappedSize
    simp only [List.length_nil, Nat.zero_add, clip] at cappedSize
    omega
  exact ⟨many, by rw [cappedMarks, fullMarks]; dsimp only [clip]; omega⟩

private theorem word_map_preserving_marks_and_height
    (runs : List Run) (changeRun : Run → Run)
    (marks : ∀ r ∈ runs, (changeRun r).marks = r.marks)
    (levels : ∀ r ∈ runs, (changeRun r).height = r.height) :
    word (runs.map changeRun) = word runs := by
  induction runs with
  | nil => rfl
  | cons r rest ih =>
    have tail := ih (fun t tm => marks t (List.mem_cons_of_mem _ tm))
      (fun t tm => levels t (List.mem_cons_of_mem _ tm))
    cases rest with
    | nil => simp [word, marks r List.mem_cons_self]
    | cons t rest =>
      change (word (changeRun r :: (t :: rest).map changeRun)) = word (r :: t :: rest)
      let letters (r : Run) := r.marks.map (fun (m : Mark) => if m.2 = Ray.north then Junction.north else .south)
      change letters (changeRun r) ++
          [if (changeRun t).height < (changeRun r).height then Junction.east else .west] ++
          word ((t :: rest).map changeRun) =
        letters r ++ [if t.height < r.height then Junction.east else .west] ++ word (t :: rest)
      rw [tail, levels r List.mem_cons_self, levels t (List.mem_cons_of_mem _ List.mem_cons_self)]
      simp only [letters, marks r List.mem_cons_self]

private theorem word_cons_of_join (pre : List Run) (a b : Run) (post : List Run) :
    word (pre ++ a :: b :: post) =
      word (pre ++ [a]) ++ (if b.height < a.height then Junction.east else .west) :: word (b :: post) := by
  induction pre with
  | nil => simp [word, List.append_assoc]
  | cons r rest ih =>
    cases rest with
    | nil => simp [word, List.append_assoc]
    | cons t rest =>
      let start := r.marks.map (fun m => if m.2 = Ray.north then Junction.north else .south) ++
        [if t.height < r.height then Junction.east else .west]
      change start ++ word ((t :: rest) ++ a :: b :: post) =
        (start ++ word ((t :: rest) ++ [a])) ++
          (if b.height < a.height then Junction.east else .west) :: word (b :: post)
      rw [ih]
      simp only [List.append_assoc]

/-- The capped word retains the two left fragments with three turns
between them and one final turn. -/
theorem word_leftThreePortCap_of_marks_before {pre middle : List Run} {a b c : Run} {line top : Nat}
    (before : ∀ r ∈ pre ++ a :: b :: (middle ++ [c]), ∀ m ∈ r.marks, m.1 < line) :
    ∃ enter hinge leave finish,
      enter.switchWalls = false ∧ hinge.switchWalls = false ∧
      leave.switchWalls = false ∧ finish.switchWalls = false ∧
      word (leftThreePortCap pre middle a b c line top) =
        word (pre ++ [a]) ++ [enter, hinge, leave] ++ word (b :: (middle ++ [c])) ++ [finish] := by
  let core := pre ++ a :: b :: (middle ++ [c])
  let move (r : Run) := r.moveRightBoundary line (boundaryPortX line top r)
  let A := capTowardLeft line top 0 a
  let B := capTowardRight line top 0 b
  let C := capTowardLeft line top 1 c
  let turn (u v : Run) := if v.height < u.height then Junction.east else Junction.west
  have isTurn (u v : Run) : (turn u v).switchWalls = false := by unfold turn; split <;> rfl
  refine ⟨turn (move a) A, turn A B, turn B (move b), turn (move c) C,
    isTurn .., isTurn .., isTurn .., isTurn .., ?_⟩
  have keeps (rs : List Run) (sub : ∀ r ∈ rs, r ∈ core) : word (rs.map move) = word rs :=
    word_map_preserving_marks_and_height rs move
      (fun r mem => moveRightBoundary_marks_of_below (before r (sub r mem))) (fun _ _ => rfl)
  have left : word (pre.map move ++ [move a]) = word (pre ++ [a]) := by
    rw [← List.map_singleton, ← List.map_append]
    exact keeps _ (fun r mem => by simp only [core, List.mem_append, List.mem_cons] at mem ⊢; tauto)
  have right : word (move b :: (middle.map move ++ [move c])) = word (b :: (middle ++ [c])) := by
    have stays := keeps (b :: (middle ++ [c]))
      (fun r mem => List.mem_append_right _ (List.mem_cons_of_mem _ mem))
    simpa only [List.map_cons, List.map_append, List.map_nil] using stays
  have baseRead : word ((move b :: (middle.map move ++ [move c])) ++ [C]) =
      word (b :: (middle ++ [c])) ++ [turn (move c) C] := by
    have append := word_snoc_unmarked (move b :: middle.map move) (move c) C rfl
    simp only [List.cons_append, turn] at append ⊢
    rw [← right]
    exact append
  change word (pre.map move ++ move a :: A :: B :: move b :: (middle.map move ++ [move c, C])) = _
  rw [word_cons_of_join, left]
  have capRead : word (A :: B :: move b :: (middle.map move ++ [move c, C])) =
      [turn A B, turn B (move b)] ++ word ((move b :: (middle.map move ++ [move c])) ++ [C]) := by
    simp only [word, A, B, capTowardLeft, capTowardRight, turn, List.map_nil, List.nil_append, List.cons_append,
      List.append_assoc]
  rw [capRead, baseRead]
  simp only [turn, List.append_assoc, List.cons_append]

/-- Staggering a boundary keeps a column's level, left endpoint, and
heading, while allowing its right endpoint to move farther out. -/
def StaggeredColumnData (old new : Nat × Nat × Nat) : Prop :=
  new.1 = old.1 ∧ min new.2.1 new.2.2 = min old.2.1 old.2.2 ∧
    max old.2.1 old.2.2 ≤ max new.2.1 new.2.2 ∧
    (new.2.1 < new.2.2 ↔ old.2.1 < old.2.2)

/-- Moving boundary endpoints preserves the order of column data. -/
theorem staggeredColumnData_of_move {runs : List Run} {line : Nat}
    (ordered : runs.all Run.wellOrdered = true) (right : ∀ r ∈ runs, r.right ≤ line)
    (new : Run → Nat) (outward : ∀ r ∈ runs, line ≤ new r) :
    List.Forall₂ StaggeredColumnData (DiagramSeparator.columnData runs)
      (DiagramSeparator.columnData (runs.map fun r => r.moveRightBoundary line (new r))) := by
  let move (r : Run) := r.moveRightBoundary line (new r)
  let f (r : Run) (p : Nat) := if p = line then new r else p
  let data (r : Run) := (r.points.zip r.points.tail).map (r.height, ·)
  have one (r : Run) (mem : r ∈ runs) : List.Forall₂ StaggeredColumnData (data r) (data (move r)) := by
    have points : (move r).points = r.points.map (f r) := by
      simp [move, f, Run.moveRightBoundary, Run.reindex, Run.points, List.map_map, Function.comp_def]
      intro x ray member
      rfl
    unfold data
    rw [points, ← List.map_tail, List.zip_map, List.map_map]
    apply List.forall₂_of_length_eq_of_get (by simp only [List.length_map])
    intro i od nd
    have bound : i < (r.points.zip r.points.tail).length := by simpa only [List.length_map] using od
    let pair := (r.points.zip r.points.tail)[i]'bound
    have member : pair ∈ r.points.zip r.points.tail := List.getElem_mem bound
    have ord := List.all_eq_true.mp ordered r mem
    obtain ⟨atLeft, atRight⟩ := List.of_mem_zip member
    have pBound : pair.1 ≤ line := (r.point_between_edges ord atLeft).2.trans (right r mem)
    have qBound : pair.2 ≤ line := (r.point_between_edges ord (List.mem_of_mem_tail atRight)).2.trans (right r mem)
    have distinct : pair.1 ≠ pair.2 := by
      unfold Run.wellOrdered at ord
      have orderedPair := List.all_eq_true.mp ord pair member
      cases dir : r.forward <;> simp [dir] at orderedPair <;> omega
    simp only [List.get_eq_getElem, List.getElem_map]
    change StaggeredColumnData (r.height, pair.1, pair.2) (r.height, f r pair.1, f r pair.2)
    have out := outward r mem
    by_cases pLine : pair.1 = line <;> by_cases qLine : pair.2 = line <;>
      simp [StaggeredColumnData, f, pLine, qLine] <;> omega
  change List.Forall₂ StaggeredColumnData
    ((Segment.all runs).map fun s => (s.run.height, s.traversalEndpoints))
    ((Segment.all (runs.map move)).map fun s => (s.run.height, s.traversalEndpoints))
  simp only [Segment.all_traversalData, List.flatMap_map]
  change List.Forall₂ StaggeredColumnData (runs.flatMap data) (runs.flatMap (data ∘ move))
  have lifted (source : List Run) (row : ∀ r ∈ source,
      List.Forall₂ StaggeredColumnData (data r) (data (move r))) :
      List.Forall₂ StaggeredColumnData (source.flatMap data) (source.flatMap (data ∘ move)) := by
    induction source with
    | nil => exact List.Forall₂.nil
    | cons r rest ih =>
      exact List.rel_append (row r List.mem_cons_self)
        (ih (fun s mem => row s (List.mem_cons_of_mem _ mem)))
  exact lifted runs one

/-- The left cap construction preserves the old columns in two separately
indexed intervals. Three unmarked columns lie between or after them. -/
theorem columnData_leftThreePortCap
    {pre middle : List Run} {a b c : Run} {line top : Nat}
    (ordered : (pre ++ a :: b :: (middle ++ [c])).all Run.wellOrdered = true)
    (right : ∀ r ∈ pre ++ a :: b :: (middle ++ [c]), r.right ≤ line) :
    ∃ early later : List (Nat × Nat × Nat),
      List.Forall₂ StaggeredColumnData (DiagramSeparator.columnData (pre ++ [a])) early ∧
      List.Forall₂ StaggeredColumnData (DiagramSeparator.columnData (b :: (middle ++ [c]))) later ∧
      DiagramSeparator.columnData (leftThreePortCap pre middle a b c line top) =
        early ++ [(boundaryCapHeight top a, boundaryPortX line top a, 0),
          (boundaryCapHeight top b, 0, boundaryPortX line top b)] ++ later ++
        [(boundaryCapHeight top c, boundaryPortX line top c, 1)] := by
  let move (r : Run) := r.moveRightBoundary line (boundaryPortX line top r)
  let initial := pre ++ [a]
  let second := b :: (middle ++ [c])
  let data (rs : List Run) := DiagramSeparator.columnData rs
  have out (r : Run) (_ : r ∈ pre ++ a :: b :: (middle ++ [c])) : line ≤ boundaryPortX line top r := by
    unfold boundaryPortX
    omega
  have earlySub (r : Run) (mem : r ∈ initial) : r ∈ pre ++ a :: b :: (middle ++ [c]) := by
    simp only [initial, List.mem_append, List.mem_cons] at mem ⊢
    tauto
  have laterSub (r : Run) (mem : r ∈ second) : r ∈ pre ++ a :: b :: (middle ++ [c]) :=
    List.mem_append_right _ (List.mem_cons_of_mem _ mem)
  refine ⟨data (initial.map move), data (second.map move),
    staggeredColumnData_of_move (List.all_eq_true.mpr fun r mem => List.all_eq_true.mp ordered r (earlySub r mem))
      (fun r mem => right r (earlySub r mem)) (boundaryPortX line top) (fun r mem => out r (earlySub r mem)),
    staggeredColumnData_of_move (List.all_eq_true.mpr fun r mem => List.all_eq_true.mp ordered r (laterSub r mem))
      (fun r mem => right r (laterSub r mem)) (boundaryPortX line top) (fun r mem => out r (laterSub r mem)), ?_⟩
  change data (leftThreePortCap pre middle a b c line top) =
    data (initial.map move) ++ _ ++ data (second.map move) ++ _
  have append (rs ts : List Run) : data (rs ++ ts) = data rs ++ data ts := by
    change ((Segment.all (rs ++ ts)).map (fun s => (s.run.height, s.traversalEndpoints))) =
      (Segment.all rs).map (fun s => (s.run.height, s.traversalEndpoints)) ++
      (Segment.all ts).map (fun s => (s.run.height, s.traversalEndpoints))
    simp only [Segment.all_traversalData, List.flatMap_append]
  let A := capTowardLeft line top 0 a
  let B := capTowardRight line top 0 b
  let C := capTowardLeft line top 1 c
  have parts : leftThreePortCap pre middle a b c line top = initial.map move ++ [A, B] ++ second.map move ++ [C] := by
    simp [leftThreePortCap, initial, second, move, A, B, C, List.map_append, List.append_assoc]
  rw [parts, append, append, append]
  change _ ++ data [A, B] ++ _ ++ data [C] = _
  have a : data [A, B] = [(boundaryCapHeight top a, boundaryPortX line top a, 0),
      (boundaryCapHeight top b, 0, boundaryPortX line top b)] := by
    unfold data DiagramSeparator.columnData
    change ((Segment.all [A, B]).map (fun s => (s.run.height, s.traversalEndpoints))) = _
    rw [Segment.all_traversalData]
    rfl
  have c : data [C] = [(boundaryCapHeight top c, boundaryPortX line top c, 1)] := by
    unfold data DiagramSeparator.columnData
    change ((Segment.all [C]).map (fun s => (s.run.height, s.traversalEndpoints))) = _
    rw [Segment.all_traversalData]
    rfl
  rw [a, c]

/-- The three artificial columns extend from at or below abscissa one
past the separator, and their levels exceed the chosen upper bound. -/
theorem columnData_leftThreePortCap_with_extent
    {pre middle : List Run} {a b c : Run} {line top : Nat}
    (ordered : (pre ++ a :: b :: (middle ++ [c])).all Run.wellOrdered = true)
    (right : ∀ r ∈ pre ++ a :: b :: (middle ++ [c]), r.right ≤ line) :
    ∃ (early later : List (Nat × Nat × Nat)) (capA capB capC : Nat × Nat × Nat),
      List.Forall₂ StaggeredColumnData (DiagramSeparator.columnData (pre ++ [a])) early ∧
      List.Forall₂ StaggeredColumnData (DiagramSeparator.columnData (b :: (middle ++ [c]))) later ∧
      DiagramSeparator.columnData (leftThreePortCap pre middle a b c line top) =
        early ++ [capA, capB] ++ later ++ [capC] ∧
      ∀ d ∈ [capA, capB, capC], min d.2.1 d.2.2 ≤ 1 ∧ line < max d.2.1 d.2.2 ∧ top < d.1 := by
  obtain ⟨early, later, eData, lData, read⟩ := columnData_leftThreePortCap ordered right
  let capA := (boundaryCapHeight top a, boundaryPortX line top a, 0)
  let capB := (boundaryCapHeight top b, 0, boundaryPortX line top b)
  let capC := (boundaryCapHeight top c, boundaryPortX line top c, 1)
  have wide (r : Run) : line < boundaryPortX line top r := by unfold boundaryPortX; omega
  have high (r : Run) : top < boundaryCapHeight top r := by unfold boundaryCapHeight; omega
  refine ⟨early, later, capA, capB, capC, eData, lData, read, ?_⟩
  intro d mem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl
  · exact ⟨(min_le_right _ _).trans (Nat.zero_le _), (wide a).trans_le (le_max_left _ _), high a⟩
  · exact ⟨(min_le_left _ _).trans (Nat.zero_le _), (wide b).trans_le (le_max_right _ _), high b⟩
  · exact ⟨min_le_right _ _, (wide c).trans_le (le_max_left _ _), high c⟩

end MapFolding.RayDiagram

namespace MapFolding.RayDiagram

/-- At a staggered port the added cap always joins the incident run,
in the order specified by the run's traversal direction. -/
theorem joins_incident_boundaryCap {core ports : List Run} {line top : Nat}
    (valid : RunConditions core) (portRuns : ports.Sublist core)
    (within : ∀ r ∈ core, r.right ≤ line) (heights : ∀ r ∈ core, r.height ≤ top)
    (far : Run → Nat) (farSide : ∀ r ∈ ports, far r < line)
    {r : Run} (mem : r ∈ ports) (touches : r.right = line) :
    let move (s : Run) := s.moveRightBoundary line (boundaryPortX line top s)
    let cap (s : Run) := boundaryCap line top (far s) s
    let all := core.map move ++ ports.map cap
    if r.forward then joins all (move r) (cap r) = true else joins all (cap r) (move r) = true := by
  let move (s : Run) := s.moveRightBoundary line (boundaryPortX line top s)
  let cap (s : Run) := boundaryCap line top (far s) s
  let all := core.map move ++ ports.map cap
  change if r.forward then joins all (move r) (cap r) = true else joins all (cap r) (move r) = true
  have rMem := portRuns.subset mem
  have high : r.height < boundaryCapHeight top r := by
    have topR := heights r rMem
    unfold boundaryCapHeight
    omega
  have pos : line ≤ boundaryPortX line top r := by unfold boundaryPortX; omega
  have rData := moveRightBoundary_data (List.all_eq_true.mp valid.ordered r rMem) (within r rMem) pos
  have capData (s : Run) (sm : s ∈ ports) := boundaryCap_bounds (top := top) s (farSide s sm)
  have geometry (s : Run) (sm : s ∈ ports.map cap) :
      ∃ u ∈ core, s.height = boundaryCapHeight top u ∧ s.right = boundaryPortX line top u := by
    obtain ⟨u, um, rfl⟩ := List.mem_map.mp sm
    exact ⟨u, portRuns.subset um, (capData u um).2.2.1, (capData u um).2.1⟩
  have clear (s : Run) (sm : s ∈ all) (lower : r.height < s.height) (upper : s.height < boundaryCapHeight top r) :
      s.covers (boundaryPortX line top r) = false :=
    clear_between_port_and_cap valid within heights geometry rMem s sm lower upper
  have rDir : (move r).forward = r.forward := rData.2.2.2
  have capDir : (cap r).forward = !r.forward := (capData r mem).2.2.2.1
  have capHeight : (cap r).height = boundaryCapHeight top r := (capData r mem).2.2.1
  cases heading : r.forward
  · have d : r.finish ≤ r.start := Nat.le_of_not_gt (of_decide_eq_false heading)
    have hit : r.start = line := (max_eq_left d).symm.trans touches
    have atMove : (move r).start = boundaryPortX line top r := by
      simp [move, Run.moveRightBoundary, Run.reindex, hit]
    have atCap : (cap r).finish = boundaryPortX line top r := by
      simp [cap, boundaryCap, heading, capTowardRight]
    simp only [Bool.false_eq_true, ite_false]
    apply joins_of_clear (atCap.trans atMove.symm) (by simp [rDir, capDir, heading])
    intro s sm lower upper
    change min (cap r).height r.height < s.height at lower
    change s.height < max (cap r).height r.height at upper
    rw [capHeight, min_eq_right high.le] at lower
    rw [capHeight, max_eq_left high.le] at upper
    exact atCap ▸ clear s sm lower upper
  · have d : r.start < r.finish := of_decide_eq_true heading
    have hit : r.finish = line := (max_eq_right d.le).symm.trans touches
    have atMove : (move r).finish = boundaryPortX line top r := by
      simp [move, Run.moveRightBoundary, Run.reindex, hit]
    have atCap : (cap r).start = boundaryPortX line top r := by
      simp [cap, boundaryCap, heading, capTowardLeft]
    simp only [ite_true]
    apply joins_of_clear (atMove.trans atCap.symm) (by simp [rDir, capDir, heading])
    intro s sm lower upper
    change min r.height (cap r).height < s.height at lower
    change s.height < max r.height (cap r).height at upper
    rw [capHeight, min_eq_left high.le] at lower
    rw [capHeight, max_eq_right high.le] at upper
    exact atMove ▸ clear s sm lower upper

end MapFolding.RayDiagram
