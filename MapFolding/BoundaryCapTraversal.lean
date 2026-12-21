import MapFolding.ThreeRayCaps
import MapFolding.ExcursionNonalternation

/-! Insert and connect any number of boundary caps in traversal order. -/

namespace MapFolding.RayDiagram

@[simp] theorem boundaryCap_marks (line top far : Nat) (r : Run) :
    (boundaryCap line top far r).marks = [] := by
  unfold boundaryCap
  split <;> rfl

theorem boundaryCap_start (line top far : Nat) (r : Run) :
    (boundaryCap line top far r).start = if r.forward then boundaryPortX line top r else far := by
  unfold boundaryCap
  split <;> rfl

/-- The far endpoint is the finish of a cap on a right-going port,
and the start of a cap on a left-going port. -/
theorem boundaryCap_finish (line top far : Nat) (r : Run) :
    (boundaryCap line top far r).finish = if r.forward then far else boundaryPortX line top r := by
  unfold boundaryCap
  split <;> rfl

/-- Staggering distinguishes every new finish station at the boundary.
Far endpoints only need to be distinct among caps on outgoing ports. -/
theorem nodup_finishes_of_boundary_caps {core ports : List Run} {line top : Nat}
    (valid : RunConditions core) (portRuns : ports.Sublist core)
    (touching : ∀ p ∈ ports, p.right = line)
    (within : ∀ r ∈ core, r.right ≤ line) (heights : ∀ r ∈ core, r.height ≤ top)
    (interior : ∀ r ∈ core, ∀ s ∈ core, r.finish < line → s.finish < line → r.finish = s.finish → r = s)
    (far : Run → Nat) (overhang : ∀ p ∈ ports, ∀ r ∈ core, far p < r.left)
    (farDistinct : ∀ r ∈ ports, ∀ s ∈ ports, r.forward = true → s.forward = true → far r = far s → r = s) :
    let move (r : Run) := r.moveRightBoundary line (boundaryPortX line top r)
    let cap (r : Run) := boundaryCap line top (far r) r
    ((core.map move ++ ports.map cap).map Run.finish).Nodup := by
  let site (r : Run) := boundaryPortX line top r
  let move (r : Run) := r.moveRightBoundary line (site r)
  let cap (r : Run) := boundaryCap line top (far r) r
  change (((core.map move ++ ports.map cap).map Run.finish).Nodup)
  have siteBeyond (r : Run) : line < site r := by unfold site boundaryPortX; omega
  have distinctBySite {r s : Run} (rm : r ∈ core) (sm : s ∈ core) (same : site r = site s) : r = s := by
    apply List.inj_on_of_nodup_map valid.heights rm sm
    have rBound := heights r rm
    have sBound := heights s sm
    unfold site boundaryPortX at same
    omega
  have interiorFinish (r : Run) (rm : r ∈ core) : r.finish ≤ line :=
    (le_max_right _ _).trans (within r rm)
  have farFinish (p : Run) (pm : p ∈ ports) (r : Run) (rm : r ∈ core) : far p < r.finish :=
    (overhang p pm r rm).trans_le (min_le_right _ _)
  have farBefore (p : Run) (pm : p ∈ ports) : far p < line :=
    (farFinish p pm p (portRuns.subset pm)).trans_le (interiorFinish p (portRuns.subset pm))
  have movedAt (r : Run) : (move r).finish = if r.finish = line then site r else r.finish := rfl
  have capAt (r : Run) : (cap r).finish = if r.forward then far r else site r :=
    boundaryCap_finish line top (far r) r
  have incoming (r : Run) (rm : r ∈ ports) (heading : r.forward = false) : r.finish < line := by
    have different := r.start_ne_finish (List.all_eq_true.mp valid.ordered r (portRuns.subset rm))
    have before : r.finish ≤ r.start := Nat.le_of_not_gt (of_decide_eq_false heading)
    have right := touching r rm
    unfold Run.right at right
    omega
  rw [List.map_append, List.nodup_append]
  refine ⟨?_, ?_, ?_⟩
  · rw [List.map_map]
    apply (List.nodup_map_iff_inj_on valid.heights.of_map).mpr
    intro r rm s sm eq
    change (move r).finish = (move s).finish at eq
    rw [movedAt, movedAt] at eq
    by_cases rAt : r.finish = line <;> by_cases sAt : s.finish = line <;> simp only [rAt, sAt, ite_true, ite_false] at eq
    · exact distinctBySite rm sm eq
    · have upper := interiorFinish s sm
      have beyond := siteBeyond r
      omega
    · have upper := interiorFinish r rm
      have beyond := siteBeyond s
      omega
    · have hr := interiorFinish r rm
      have hs := interiorFinish s sm
      exact interior r rm s sm (by omega) (by omega) eq
  · rw [List.map_map]
    apply (List.nodup_map_iff_inj_on (portRuns.nodup valid.heights.of_map)).mpr
    intro r rm s sm eq
    change (cap r).finish = (cap s).finish at eq
    rw [capAt, capAt] at eq
    cases rDir : r.forward <;> cases sDir : s.forward <;>
      simp only [rDir, sDir, Bool.false_eq_true, ite_false, ite_true] at eq
    · exact distinctBySite (portRuns.subset rm) (portRuns.subset sm) eq
    · have before := farBefore s sm
      have beyond := siteBeyond r
      omega
    · have before := farBefore r rm
      have beyond := siteBeyond s
      omega
    · exact farDistinct r rm s sm rDir sDir eq
  · intro x xm y ym equal
    obtain ⟨u, um, rfl⟩ := List.mem_map.mp xm
    obtain ⟨v, vm, rfl⟩ := List.mem_map.mp ym
    obtain ⟨r, rm, rfl⟩ := List.mem_map.mp um
    obtain ⟨s, sm, rfl⟩ := List.mem_map.mp vm
    rw [movedAt, capAt] at equal
    by_cases rAt : r.finish = line <;> cases sDir : s.forward <;>
      simp only [rAt, sDir, Bool.false_eq_true, ite_false, ite_true] at equal
    · have same := distinctBySite rm (portRuns.subset sm) equal
      exact (incoming s sm sDir).ne (same ▸ rAt)
    · have before := farBefore s sm
      have beyond := siteBeyond r
      omega
    · have upper := interiorFinish r rm
      have beyond := siteBeyond s
      omega
    · exact (farFinish s sm r rm).ne equal.symm

end MapFolding.RayDiagram

namespace MapFolding.RayDiagram

open RayMatching

/-- The cap insertion preserves distinct stations and leaves every old
mark clear of the new stations. The first station is either retained
from the original path or is the far end of an unmatched initial cap. -/
theorem RunConnections.of_boundary_caps {core ports result : List Run} {line top : Nat}
    (valid : RunConditions core) (portRuns : ports.Sublist core)
    (touching : ∀ p ∈ ports, p.right = line)
    (within : ∀ r ∈ core, r.right ≤ line) (heights : ∀ r ∈ core, r.height ≤ top)
    (interior : ∀ r ∈ core, ∀ s ∈ core, r.finish < line → s.finish < line → r.finish = s.finish → r = s)
    (marksClear : ∀ r ∈ core, ∀ m ∈ r.marks, ∀ s ∈ core, s.finish < line → m.1 ≠ s.finish)
    (far : Run → Nat) (overhang : ∀ p ∈ ports, ∀ r ∈ core, far p < r.left)
    (farDistinct : ∀ r ∈ ports, ∀ s ∈ ports, r.forward = true → s.forward = true → far r = far s → r = s)
    (perm : (core.map (fun r => r.moveRightBoundary line (boundaryPortX line top r)) ++
      ports.map (fun r => boundaryCap line top (far r) r)).Perm result)
    (head :
      (∃ r ∈ core, r.start < line ∧
        result.head? = some (r.moveRightBoundary line (boundaryPortX line top r)) ∧
        (∀ s ∈ core, s.finish < line → r.start ≠ s.finish) ∧
        (∀ s ∈ core, ∀ m ∈ s.marks, m.1 ≠ r.start)) ∨
      (∃ p ∈ ports, p.forward = false ∧ result.head? = some (boundaryCap line top (far p) p) ∧
        ∀ q ∈ ports, q.forward = true → far p ≠ far q))
    (edges : ∀ u v, (u,v) ∈ result.zip result.tail → joins result u v = true) :
    RunConnections result := by
  let portX (r : Run) := boundaryPortX line top r
  let move (r : Run) := r.moveRightBoundary line (portX r)
  let cap (r : Run) := boundaryCap line top (far r) r
  have beyond (r : Run) : line < portX r := by unfold portX boundaryPortX; omega
  have movedFinish (r : Run) : (move r).finish = if r.finish = line then portX r else r.finish := rfl
  have capFinish (r : Run) : (cap r).finish = if r.forward then far r else portX r :=
    boundaryCap_finish line top (far r) r
  have bound (r : Run) (rm : r ∈ core) : r.finish ≤ line :=
    (le_max_right _ _).trans (within r rm)
  have oldMark (r : Run) (rm : r ∈ core) (m : Mark) (mm : m ∈ r.marks) :
      r.left < m.1 ∧ m.1 < line := by
    have inside := r.mark_inside (List.all_eq_true.mp valid.ordered r rm) mm
    exact ⟨inside.1, inside.2.trans_le (within r rm)⟩
  have newMark (r : Run) (rm : r ∈ core) : (move r).marks = r.marks :=
    (moveRightBoundary_data (List.all_eq_true.mp valid.ordered r rm) (within r rm) (beyond r).le).2.2.1
  have finishCases (x : Nat) (mem : x ∈ result.map Run.finish) :
      (∃ r ∈ core, r.finish < line ∧ x = r.finish) ∨ line < x ∨
      ∃ p ∈ ports, p.forward = true ∧ x = far p := by
    obtain ⟨r, rm, rfl⟩ := List.mem_map.mp mem
    rcases List.mem_append.mp (perm.mem_iff.mpr rm) with retained | capped
    · obtain ⟨s, sm, rfl⟩ := List.mem_map.mp retained
      change (∃ t ∈ core, t.finish < line ∧ (move s).finish = t.finish) ∨ line < (move s).finish ∨
        ∃ p ∈ ports, p.forward = true ∧ (move s).finish = far p
      rw [movedFinish]
      by_cases atCut : s.finish = line
      · exact Or.inr (Or.inl (by simpa only [atCut, ite_true] using beyond s))
      · have left : s.finish < line := lt_of_le_of_ne (bound s sm) atCut
        exact Or.inl ⟨s, sm, left, ite_eq_right atCut⟩
    · obtain ⟨s, sm, rfl⟩ := List.mem_map.mp capped
      change (∃ t ∈ core, t.finish < line ∧ (cap s).finish = t.finish) ∨ line < (cap s).finish ∨
        ∃ p ∈ ports, p.forward = true ∧ (cap s).finish = far p
      rw [capFinish]
      cases heading : s.forward
      · exact Or.inr (Or.inl (by simpa only [heading, Bool.false_eq_true, ite_false] using beyond s))
      · exact Or.inr (Or.inr ⟨s, sm, heading, rfl⟩)
  have finishes : (result.map Run.finish).Nodup := (perm.map Run.finish).nodup_iff.mp
    (nodup_finishes_of_boundary_caps valid portRuns touching within heights interior far overhang farDistinct)
  have marks (r : Run) (mem : r ∈ result) (m : Mark) (mm : m ∈ r.marks) :
      ∃ s ∈ core, m ∈ s.marks := by
    rcases List.mem_append.mp (perm.mem_iff.mpr mem) with retained | capped
    · obtain ⟨s, sm, rfl⟩ := List.mem_map.mp retained
      exact ⟨s, sm, newMark s sm ▸ mm⟩
    · obtain ⟨t, _, rfl⟩ := List.mem_map.mp capped
      change m ∈ (boundaryCap line top (far t) t).marks at mm
      simp at mm
  have clear (r : Run) (rm : r ∈ core) (m : Mark) (mm : m ∈ r.marks) : m.1 ∉ result.map Run.finish := by
    intro mem
    obtain ⟨lo, hi⟩ := oldMark r rm m mm
    rcases finishCases m.1 mem with ⟨s, sm, left, eq⟩ | above | ⟨p, pm, _, atFar⟩
    · exact marksClear r rm m mm s sm left eq
    · exact lt_asymm hi above
    · exact ((overhang p pm r rm).trans lo).ne atFar.symm
  rcases head with ⟨r, rm, left, reads, avoid, clearHead⟩ | ⟨p, pm, heading, reads, avoid⟩
  · have first : (move r).start = r.start := by
      simp [move, Run.moveRightBoundary, Run.reindex, left.ne]
    have sites : stationAbscissas result = r.start :: result.map Run.finish := by
      simpa [stationAbscissas, reads] using congrArg (fun x => x :: result.map Run.finish) first
    refine ⟨?_, edges, ?_⟩
    · rw [sites, List.nodup_cons]
      refine ⟨fun mem => ?_, finishes⟩
      rcases finishCases r.start mem with ⟨s, sm, before, eq⟩ | above | ⟨q, qm, _, eq⟩
      · exact avoid s sm before eq
      · exact lt_asymm left above
      · exact ((overhang q qm r rm).trans_le (min_le_left _ _)).ne eq.symm
    · intro s sm m mm
      obtain ⟨t, tm, mark⟩ := marks s sm m mm
      rw [sites]
      exact fun hit => (List.mem_cons.mp hit).elim (clearHead t tm m mark) (clear t tm m mark)
  · have first : (cap p).start = far p := by
      simp [cap, boundaryCap_start, heading]
    have sites : stationAbscissas result = far p :: result.map Run.finish := by
      simpa [stationAbscissas, reads] using congrArg (fun x => x :: result.map Run.finish) first
    have lower (r : Run) (rm : r ∈ core) : far p < r.finish :=
      (overhang p pm r rm).trans_le (min_le_right _ _)
    have left : far p < line := (lower p (portRuns.subset pm)).trans_le (bound p (portRuns.subset pm))
    refine ⟨?_, edges, ?_⟩
    · rw [sites, List.nodup_cons]
      refine ⟨fun mem => ?_, finishes⟩
      rcases finishCases (far p) mem with ⟨s, sm, _, eq⟩ | above | ⟨q, qm, leaves, eq⟩
      · exact (lower s sm).ne eq
      · exact lt_asymm left above
      · exact avoid q qm leaves eq
    · intro s sm m mm
      obtain ⟨t, tm, mark⟩ := marks s sm m mm
      have space := (overhang p pm t tm).trans (oldMark t tm m mark).1
      rw [sites]
      exact fun hit => (List.mem_cons.mp hit).elim space.ne.symm (clear t tm m mark)

end MapFolding.RayDiagram

namespace MapFolding.RayDiagram

private theorem head_flatMap_of_nonempty {α β : Type} {f : α → List β} {a : α} {rest : List α}
    (nonempty : f a ≠ []) : ((a :: rest).flatMap f).head? = (f a).head? := by
  rw [List.flatMap_cons]
  cases eq : f a with
  | nil => exact (nonempty eq).elim
  | cons => rfl

/-- Every adjacent pair after expanding elements lies either inside one
expansion or between two adjacent original elements. -/
private theorem adjacent_flatMap {α β : Type} (f : α → List β) {xs : List α}
    (nonempty : ∀ a ∈ xs, f a ≠ []) {u v : β}
    (edge : (u,v) ∈ (xs.flatMap f).zip (xs.flatMap f).tail) :
    (∃ a ∈ xs, (u,v) ∈ (f a).zip (f a).tail) ∨
      ∃ a b, (a,b) ∈ xs.zip xs.tail ∧ (f a).getLast? = some u ∧ (f b).head? = some v := by
  induction xs with
  | nil => simp at edge
  | cons a tail ih =>
    cases tail with
    | nil => exact Or.inl ⟨a, List.mem_cons_self, by simpa using edge⟩
    | cons b tail =>
      have fa := nonempty a List.mem_cons_self
      have fb := nonempty b (by simp)
      let z := (f a).getLast fa
      have ends : f a = (f a).dropLast ++ [z] := (List.dropLast_append_getLast fa).symm
      have back : (f a).getLast? = some z := List.getLast?_eq_some_getLast fa
      cases reads : f b with
      | nil => exact (fb reads).elim
      | cons p ps =>
        have after : (b :: tail).flatMap f = p :: (ps ++ tail.flatMap f) := by simp [reads]
        have expanded : ((a :: b :: tail).flatMap f) = (f a).dropLast ++ z :: (p :: (ps ++ tail.flatMap f)) := by
          rw [List.flatMap_cons, after, ends]
          simp [List.append_assoc]
        rw [expanded, zip_tail_at_crossing, ← ends] at edge
        rcases List.mem_append.mp edge with inside | suffix
        · exact Or.inl ⟨a, List.mem_cons_self, inside⟩
        · change (u,v) ∈ (z,p) :: (p :: (ps ++ tail.flatMap f)).zip (ps ++ tail.flatMap f) at suffix
          rcases List.mem_cons.mp suffix with equal | remainder
          · obtain ⟨rfl, rfl⟩ := Prod.mk.inj equal
            exact Or.inr ⟨a,b,by simp, back, by simp [reads]⟩
          · have previous := ih (fun s sm => nonempty s (List.mem_cons_of_mem _ sm)) (by rwa [after])
            rcases previous with ⟨s, mem, inside⟩ | ⟨s,t,next,ends,begins⟩
            · exact Or.inl ⟨s, List.mem_cons_of_mem _ mem, inside⟩
            · exact Or.inr ⟨s,t,List.mem_cons_of_mem _ next,ends,begins⟩

/-- Insert the cap beside its port, leaving nonport runs in place. -/
def expandBoundaryRun (line top : Nat) (far : Run → Nat) (r : Run) : List Run :=
  let moved := r.moveRightBoundary line (boundaryPortX line top r)
  let cap := boundaryCap line top (far r) r
  if r.right = line then if r.forward then [moved, cap] else [cap, moved] else [moved]

/-- The traversal order of all moved runs and their boundary caps. -/
def insertBoundaryCaps (line top : Nat) (far : Run → Nat) (core : List Run) : List Run :=
  core.flatMap (expandBoundaryRun line top far)

theorem insertBoundaryCaps_perm (line top : Nat) (far : Run → Nat) (core : List Run) :
    ((core.map (fun r => r.moveRightBoundary line (boundaryPortX line top r))) ++
      ((core.filter fun r => r.right = line).map (fun r => boundaryCap line top (far r) r))).Perm
      (insertBoundaryCaps line top far core) := by
  unfold insertBoundaryCaps
  induction core with
  | nil => simp
  | cons r tail ih =>
    let move := r.moveRightBoundary line (boundaryPortX line top r)
    let cap := boundaryCap line top (far r) r
    let moved := tail.map (fun r => r.moveRightBoundary line (boundaryPortX line top r))
    let caps := (tail.filter fun r => r.right = line).map (fun r => boundaryCap line top (far r) r)
    have slide : (moved ++ cap :: caps).Perm (cap :: (moved ++ caps)) := List.perm_middle
    by_cases touch : r.right = line
    · cases heading : r.forward
      · have perm := ((slide.cons move).trans (List.Perm.swap cap move _)).trans ((ih.cons move).cons cap)
        simpa [move, cap, expandBoundaryRun, touch, heading] using perm
      · have perm := (slide.cons move).trans ((ih.cons cap).cons move)
        simpa [move, cap, expandBoundaryRun, touch, heading] using perm
    · simpa [move, expandBoundaryRun, touch] using ih.cons move

end MapFolding.RayDiagram

namespace MapFolding.RayDiagram

private theorem boundary_finish_iff {r : Run} {line : Nat}
    (ordered : r.wellOrdered = true) :
    (r.right = line ∧ r.forward = true ↔ r.finish = line ∧ r.start < line) ∧
      (r.right = line ∧ r.forward = false ↔ r.start = line ∧ r.finish < line) := by
  have distinct := r.start_ne_finish ordered
  simp only [Run.forward, decide_eq_true_eq, decide_eq_false_iff_not, Run.right]
  omega

set_option maxHeartbeats 650000 in
/-- The inserted caps preserve interior connectors and connect each
matched pair of boundary ports. -/
theorem insertBoundaryCaps_joins {core : List Run} {line top : Nat} (mate : Nat → Nat)
    (valid : RunConditions core)
    (within : ∀ r ∈ core, r.right ≤ line) (heights : ∀ r ∈ core, r.height ≤ top)
    (margin : ∀ r ∈ core, top + 1 + top < r.left)
    (involutive : Function.Involutive mate)
    (nonalternating : ∀ a b, ¬ Alternates a (mate a) b (mate b))
    (connections : ∀ a b, (a,b) ∈ core.zip core.tail →
      (a.finish < line ∧ b.start < line ∧ joins core a b = true) ∨
      (a.finish = line ∧ b.start = line ∧ mate (boundaryCapHeight top a) = boundaryCapHeight top b)) :
    let far (r : Run) := min (boundaryCapHeight top r) (mate (boundaryCapHeight top r))
    let result := insertBoundaryCaps line top far core
    ∀ u v, (u,v) ∈ result.zip result.tail → joins result u v = true := by
  let far (r : Run) := min (boundaryCapHeight top r) (mate (boundaryCapHeight top r))
  let result := insertBoundaryCaps line top far core
  let ports := core.filter fun r => r.right = line
  let site (r : Run) := boundaryPortX line top r
  let move (r : Run) := r.moveRightBoundary line (site r)
  let cap (r : Run) := boundaryCap line top (far r) r
  let moved := core.map move
  let caps := ports.map cap
  have perm : (moved ++ caps).Perm result := insertBoundaryCaps_perm line top far core
  have portSub : ports.Sublist core := List.filter_sublist
  have beyond (r : Run) : line ≤ site r := by unfold site boundaryPortX; omega
  have farMargin (p : Run) (r : Run) (rm : r ∈ core) : far p < r.left := by
    have bound := margin r rm
    dsimp [far, boundaryCapHeight]
    omega
  have atFar (p : Run) (pm : p ∈ ports) : far p < line := by
    have mem := portSub.subset pm
    have minMax : p.left ≤ p.right := by unfold Run.left Run.right; omega
    exact (farMargin p p mem).trans_le (minMax.trans (within p mem))
  have ord (r : Run) (rm : r ∈ core) : r.wellOrdered = true := List.all_eq_true.mp valid.ordered r rm
  have capAbove (s : Run) (sm : s ∈ caps) : top < s.height := by
    obtain ⟨p, pm, rfl⟩ := List.mem_map.mp sm
    change top < (boundaryCap line top (far p) p).height
    rw [(boundaryCap_bounds (top := top) p (atFar p pm)).2.2.1]
    unfold boundaryCapHeight
    omega
  have transport {a b : Run} (joined : joins (moved ++ caps) a b = true) : joins result a b = true := by
    simp only [joins, Bool.and_eq_true] at joined ⊢
    exact ⟨joined.1, List.all_eq_true.mpr fun r mem => List.all_eq_true.mp joined.2 r (perm.mem_iff.mpr mem)⟩
  have internal (a b : Run) (am : a ∈ core) (bm : b ∈ core)
      (aBefore : a.finish < line) (bBefore : b.start < line) (joined : joins core a b = true) :
      joins result (move a) (move b) = true := by
    have old : joins moved (move a) (move b) = true :=
      (joins_moveRightBoundary valid site within (fun r _ => beyond r) am bm aBefore bBefore).trans joined
    have old' := old
    simp only [joins, Bool.and_eq_true] at old' ⊢
    refine ⟨old'.1, List.all_eq_true.mpr ?_⟩
    intro s sm
    rcases List.mem_append.mp (perm.mem_iff.mpr sm) with inside | added
    · exact List.all_eq_true.mp old'.2 s inside
    · have upper := capAbove s added
      have aBound := heights a am
      have bBound := heights b bm
      have outside : ¬(min (move a).height (move b).height < s.height ∧ s.height < max (move a).height (move b).height) := by
        change ¬(min a.height b.height < s.height ∧ s.height < max a.height b.height)
        omega
      simp only [outside, decide_false, Bool.false_and, Bool.not_false]
  have capPair (a b : Run) (am : a ∈ ports) (bm : b ∈ ports) (aDir : a.forward = true) (bDir : b.forward = false)
      (paired : mate (boundaryCapHeight top a) = boundaryCapHeight top b) : joins result (cap a) (cap b) = true := by
    apply transport
    have data (p : Run) (pm : p ∈ ports) := boundaryCap_bounds (top := top) p (atFar p pm)
    have finish : (cap a).finish = far a := by simp [cap, boundaryCap_finish, aDir]
    have start : (cap b).start = far b := by simp [cap, boundaryCap_start, bDir]
    have sameFar : far a = far b := by
      unfold far
      rw [← paired, involutive, min_comm]
    have capHeight (r : Run) (rm : r ∈ ports) : (cap r).height = boundaryCapHeight top r :=
      (data r rm).2.2.1
    apply joins_of_nonalternating_caps involutive nonalternating
    · intro r rm
      obtain ⟨p, pm, rfl⟩ := List.mem_map.mp rm
      rw [capHeight p pm]
      exact (data p pm).1
    · intro r rm
      obtain ⟨q, qm, rfl⟩ := List.mem_map.mp rm
      rw [finish, (moveRightBoundary_data (ord q qm) (within q qm) (beyond q)).1]
      exact farMargin a q qm
    · rwa [capHeight a am, capHeight b bm]
    · rw [finish, capHeight a am, capHeight b bm, ← paired]
    · rw [finish, start, sameFar]
    · have dirA : (cap a).forward = !a.forward := (data a am).2.2.2.1
      have dirB : (cap b).forward = !b.forward := (data b bm).2.2.2.1
      simp [dirA, dirB, aDir, bDir]
  change ∀ (u v : Run), (u,v) ∈ result.zip result.tail → joins result u v = true
  intro u v edge
  have openEdge : (u,v) ∈ (core.flatMap (expandBoundaryRun line top far)).zip
      (core.flatMap (expandBoundaryRun line top far)).tail := edge
  have nonempty (r : Run) (_ : r ∈ core) : expandBoundaryRun line top far r ≠ [] := by
    unfold expandBoundaryRun
    split
    · split <;> simp
    · simp
  rcases adjacent_flatMap _ nonempty openEdge with ⟨r, rm, paired⟩ | ⟨a,b,old,finish,start⟩
  · by_cases touch : r.right = line
    · have rPort : r ∈ ports := by simp [ports, rm, touch]
      have joined := joins_incident_boundaryCap valid portSub within heights far atFar rPort touch
      cases heading : r.forward <;> simp [expandBoundaryRun, touch, heading] at paired
      · obtain ⟨rfl, rfl⟩ := paired
        exact transport (by simpa only [heading, Bool.false_eq_true, ite_false] using joined)
      · obtain ⟨rfl, rfl⟩ := paired
        exact transport (by simpa only [heading, ite_true] using joined)
    · simp [expandBoundaryRun, touch] at paired
  · have am := (List.of_mem_zip old).1
    have bm := List.mem_of_mem_tail (List.of_mem_zip old).2
    rcases connections a b old with ⟨aBefore, bBefore, joined⟩ | ⟨aAt, bAt, paired⟩
    · have aEq : (expandBoundaryRun line top far a).getLast? = some (move a) := by
        by_cases aTouch : a.right = line
        · cases aDir : a.forward
          · simp [expandBoundaryRun, aTouch, aDir, move, site]
          · exact (((boundary_finish_iff (ord a am)).1.mp ⟨aTouch, aDir⟩).1 ▸ aBefore).false.elim
        · simp [expandBoundaryRun, aTouch, move, site]
      have bEq : (expandBoundaryRun line top far b).head? = some (move b) := by
        by_cases bTouch : b.right = line
        · cases bDir : b.forward
          · exact (((boundary_finish_iff (ord b bm)).2.mp ⟨bTouch, bDir⟩).1 ▸ bBefore).false.elim
          · simp [expandBoundaryRun, bTouch, bDir, move, site]
        · simp [expandBoundaryRun, bTouch, move, site]
      have hu := Option.some.inj (aEq.symm.trans finish)
      have hv := Option.some.inj (bEq.symm.trans start)
      rw [← hu, ← hv]
      exact internal a b am bm aBefore bBefore joined
    · have aTouch : a.right = line :=
        Nat.le_antisymm (within a am) (aAt ▸ le_max_right a.start a.finish)
      have bTouch : b.right = line :=
        Nat.le_antisymm (within b bm) (bAt ▸ le_max_left b.start b.finish)
      have aDir : a.forward = true := by
        cases heading : a.forward
        · have left := ((boundary_finish_iff (ord a am)).2.mp ⟨aTouch, heading⟩).2
          omega
        · rfl
      have bDir : b.forward = false := by
        cases heading : b.forward
        · rfl
        · have left := ((boundary_finish_iff (ord b bm)).1.mp ⟨bTouch, heading⟩).2
          omega
      have hu : cap a = u := by simpa [expandBoundaryRun, aTouch, aDir, cap] using finish
      have hv : cap b = v := by simpa [expandBoundaryRun, bTouch, bDir, cap] using start
      rw [← hu, ← hv]
      exact capPair a b (by simp [ports, am, aTouch]) (by simp [ports, bm, bTouch]) aDir bDir paired

end MapFolding.RayDiagram
