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

/-- Expanding a nonempty first element preserves its first entry. -/
theorem head_flatMap_of_nonempty {α β : Type} {f : α → List β} {a : α} {rest : List α}
    (nonempty : f a ≠ []) : ((a :: rest).flatMap f).head? = (f a).head? := by
  rw [List.flatMap_cons]
  cases eq : f a with
  | nil => exact (nonempty eq).elim
  | cons => rfl

/-- Every adjacent pair after expanding elements lies either inside one
expansion or between two adjacent original elements. -/
theorem adjacent_flatMap {α β : Type} (f : α → List β) {xs : List α}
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

namespace MapFolding.RayDiagram

open RayMatching

/-- The left slice with one staggered cap for each boundary port. -/
def capLeftSlice (runs : List Run) (line top : Nat) : List Run :=
  let pairs := (leftSlicePortEdges runs line).map
    (fun (a,b) => (boundaryCapHeight top a, boundaryCapHeight top b))
  let mate := portMate pairs
  let far (r : Run) := min (boundaryCapHeight top r) (mate (boundaryCapHeight top r))
  insertBoundaryCaps line top far (slice runs 0 line)

private theorem port_edge_directions {runs : List Run} {line : Nat} (valid : RunConditions (slice runs 0 line))
    (within : ∀ r ∈ slice runs 0 line, r.right ≤ line) {p q : Run} (mem : (p,q) ∈ leftSlicePortEdges runs line) :
    p.forward = true ∧ q.forward = false ∧ q ∈ (slice runs 0 line).tail := by
  have source := List.mem_filter.mp mem
  obtain ⟨hitP, hitQ⟩ := Bool.and_eq_true_iff.mp source.2
  have atP : p.finish = line := of_decide_eq_true hitP
  have atQ : q.start = line := of_decide_eq_true hitQ
  have pm := (List.of_mem_zip source.1).1
  have qm := List.mem_of_mem_tail (List.of_mem_zip source.1).2
  have pWide := p.start_ne_finish (List.all_eq_true.mp valid.ordered p pm)
  have qWide := q.start_ne_finish (List.all_eq_true.mp valid.ordered q qm)
  have pMax := within p pm
  have qMax := within q qm
  unfold Run.right at pMax qMax
  exact ⟨decide_eq_true (by omega), decide_eq_false (by omega), (List.of_mem_zip source.1).2⟩

private theorem capHeight_inj_on {core : List Run} {top : Nat}
    (valid : RunConditions core) (bound : ∀ r ∈ core, r.height ≤ top)
    {r s : Run} (rm : r ∈ core) (sm : s ∈ core)
    (eq : boundaryCapHeight top r = boundaryCapHeight top s) : r = s := by
  apply List.inj_on_of_nodup_map valid.heights rm sm
  have rBound := bound r rm
  have sBound := bound s sm
  unfold boundaryCapHeight at eq
  omega

set_option maxHeartbeats 820000 in
/-- Cap a left slice whose horizontal conditions already hold.
The initial cap, when present, is unmatched. -/
theorem capLeftSlice_conditions_of_connections {runs : List Run} {line top : Nat}
    (original : RunConnections runs) (conditions : RunConditions runs) (valid : RunConditions (slice runs 0 line))
    (fresh : line ∉ stationAbscissas runs) (noLeft : ∀ r ∈ runs, r.left ≠ line)
    (bounded : ∀ r ∈ runs, r.height ≤ top)
    (margin : ∀ r ∈ slice runs 0 line, top + 1 + top < r.left)
    (hasPort : ∃ r ∈ slice runs 0 line, r.right = line) :
    RunConnections (capLeftSlice runs line top) ∧ RunConditions (capLeftSlice runs line top) := by
  classical
  let core := slice runs 0 line
  let ports := core.filter fun r => r.right = line
  let edges := leftSlicePortEdges runs line
  let height := boundaryCapHeight top
  let pairs := edges.map fun (a,b) => (height a, height b)
  let mate := portMate pairs
  let far (r : Run) := min (height r) (mate (height r))
  let move (r : Run) := r.moveRightBoundary line (boundaryPortX line top r)
  let cap (r : Run) := boundaryCap line top (far r) r
  let result := insertBoundaryCaps line top far core
  have within (r : Run) (mem : r ∈ core) : r.right ≤ line := by
    obtain ⟨s, _, h, rfl⟩ := mem_slice.mp mem
    rw [(Run.clipped_bounds h).2.1]
    exact min_le_left _ _
  have levels (r : Run) (mem : r ∈ core) : r.height ≤ top := by
    obtain ⟨s, sm, _, rfl⟩ := mem_slice.mp mem
    rw [Run.clipped_height]
    exact bounded s sm
  obtain ⟨pairDistinct, pairSeparate⟩ := leftSlice_port_pairs_of_conditions original conditions fresh noLeft valid bounded
  change (pairs.flatMap (fun (a,b) => [a,b])).Nodup at pairDistinct
  change pairs.Pairwise (fun (a,b) (c,d) => ¬ Alternates a b c d) at pairSeparate
  have involutive : Function.Involutive mate := portMate_involutive pairDistinct
  have separate : ∀ a b, ¬ Alternates a (mate a) b (mate b) := portMate_nonalternating pairDistinct pairSeparate
  have portSub : ports.Sublist core := List.filter_sublist
  have portMem (p : Run) (pm : p ∈ ports) : p ∈ core ∧ p.right = line := by
    simpa [ports] using pm
  have farMargin (p : Run) (r : Run) (rm : r ∈ core) : far p < r.left := by
    have bound := margin r rm
    dsimp [far, height, boundaryCapHeight]
    omega
  have portsPresent : ports ≠ [] := by
    intro no
    obtain ⟨r, rm, touch⟩ := hasPort
    have member : r ∈ ports := by simp [ports, core, rm, touch]
    simp [no] at member
  have perm : (core.map move ++ ports.map cap).Perm result := insertBoundaryCaps_perm line top far core
  have withCaps := valid.move_and_add_boundary_caps portSub portsPresent within levels far (fun p _ r rm => farMargin p r rm)
  have validResult : RunConditions result := withCaps.perm perm
  have joined : ∀ u v, (u,v) ∈ result.zip result.tail → joins result u v = true := by
    apply insertBoundaryCaps_joins mate valid within levels margin involutive separate
    intro a b edge
    rcases adjacent_left_slice_of_conditions original conditions.ordered fresh noLeft edge with inside | ⟨atA,atB,_⟩
    · exact Or.inl inside
    · have hit : (a,b) ∈ edges := List.mem_filter.mpr ⟨edge, by simp [atA, atB]⟩
      have pair : (height a, height b) ∈ pairs := List.mem_map.mpr ⟨(a,b), hit, rfl⟩
      exact Or.inr ⟨atA, atB, (portMate_at_pair pairDistinct pair).1⟩
  have samePort {p q : Run} (pm : p ∈ core) (qm : q ∈ core) (same : height p = height q) : p = q :=
    capHeight_inj_on valid levels pm qm same
  have pairRuns {p q : Run} (pm : p ∈ core) (qm : q ∈ core)
      (pair : (height p, height q) ∈ pairs) : (p,q) ∈ edges := by
    obtain ⟨⟨a,b⟩,em,eq⟩ := List.mem_map.mp pair
    have dom := List.mem_filter.mp em
    obtain ⟨aEq,bEq⟩ := Prod.mk.inj eq
    rw [← samePort (List.of_mem_zip dom.1).1 pm aEq, ← samePort (List.mem_of_mem_tail (List.of_mem_zip dom.1).2) qm bEq]
    exact em
  have matchOfEqualFar {p q : Run} (pm : p ∈ core) (qm : q ∈ core) (eq : far p = far q) :
      p = q ∨ (p,q) ∈ edges ∨ (q,p) ∈ edges := by
    have repr := (min_mate_eq_iff involutive (height p) (height q)).mp eq
    rcases repr with same | matched
    · exact Or.inl (samePort pm qm same)
    rcases portMate_pair_or_fixed pairDistinct (height p) with fixed | pair | pair
    · exact Or.inl (samePort pm qm (fixed.symm.trans matched))
    · exact Or.inr (Or.inl (pairRuns pm qm (matched ▸ pair)))
    · exact Or.inr (Or.inr (pairRuns qm pm (matched ▸ pair)))
  have farDistinct (p : Run) (pm : p ∈ ports) (q : Run) (qm : q ∈ ports)
      (pDir : p.forward = true) (qDir : q.forward = true) (eq : far p = far q) : p = q := by
    rcases matchOfEqualFar (portSub.subset pm) (portSub.subset qm) eq with equal | left | right
    · exact equal
    · exact (Bool.false_ne_true ((port_edge_directions valid within left).2.1.symm.trans qDir)).elim
    · exact (Bool.false_ne_true ((port_edge_directions valid within right).2.1.symm.trans pDir)).elim
  have oldFinishes : (runs.map Run.finish).Nodup := original.stations.sublist (List.sublist_append_right _ _)
  have interiorFinish {r : Run} (mem : r ∈ core) (left : r.finish < line) :
      ∃ s ∈ runs, s.finish = r.finish ∧ r = s.clipped 0 line := by
    obtain ⟨s,sm,width,rfl⟩ := mem_slice.mp mem
    have finish := (clipped_left_endpoints width).2
    have below : s.finish ≤ line := by omega
    exact ⟨s,sm,((min_eq_right below).symm.trans finish.symm),rfl⟩
  have interior (r : Run) (rm : r ∈ core) (s : Run) (sm : s ∈ core)
      (rLeft : r.finish < line) (sLeft : s.finish < line) (same : r.finish = s.finish) : r = s := by
    obtain ⟨r₀, rm₀, rFinish, rfl⟩ := interiorFinish rm rLeft
    obtain ⟨s₀, sm₀, sFinish, rfl⟩ := interiorFinish sm sLeft
    exact congrArg (fun t : Run => t.clipped 0 line)
      (List.inj_on_of_nodup_map oldFinishes rm₀ sm₀ (rFinish.trans (same.trans sFinish.symm)))
  have marksClear (r : Run) (rm : r ∈ core) (m : Mark) (mark : m ∈ r.marks) (s : Run) (sm : s ∈ core)
      (before : s.finish < line) : m.1 ≠ s.finish := by
    obtain ⟨r₀, rm₀, _, rfl⟩ := mem_slice.mp rm
    obtain ⟨s₀, sm₀, sFinish, _⟩ := interiorFinish sm before
    have mark₀ := List.mem_of_mem_filter (Run.clipped_marks r₀ 0 line ▸ mark)
    intro same
    exact original.marks r₀ rm₀ m mark₀ (List.mem_append_right _ (List.mem_map.mpr ⟨s₀, sm₀, sFinish.trans same.symm⟩))
  have coreNonempty : core ≠ [] := by
    intro empty
    exact portsPresent (by simp [ports, empty])
  let start := core.head coreNonempty
  have firstCore : core.head? = some start := List.head?_eq_some_head coreNonempty
  have inCore : start ∈ core := List.head_mem coreNonempty
  have headRead : result.head? = (expandBoundaryRun line top far start).head? := by
    have read := List.cons_head_tail coreNonempty
    conv_lhs => unfold result insertBoundaryCaps; rw [← read]
    apply head_flatMap_of_nonempty
    unfold expandBoundaryRun
    split
    · split <;> simp
    · simp
  have firstOrder := List.all_eq_true.mp valid.ordered start inCore
  have noTail : start ∉ core.tail := by
    have distinct : core.Nodup := valid.heights.of_map
    rw [← List.cons_head_tail coreNonempty, List.nodup_cons] at distinct
    exact distinct.1
  refine ⟨RunConnections.of_boundary_caps valid portSub (fun p pm => (portMem p pm).2) within levels
    interior marksClear far (fun p _ r rm => farMargin p r rm) farDistinct perm ?_ joined, validResult⟩
  rcases head_leftSlice_of_conditions original conditions.ordered noLeft firstCore with ⟨a, aFirst, left, read⟩ | atCut
  · have startEq : start.start = a.start := by
      unfold Run.clipped at read
      rw [read]
      cases heading : a.forward
      · have dir : a.finish ≤ a.start := Nat.le_of_not_gt (of_decide_eq_false heading)
        simp [Run.right, max_eq_left dir, min_eq_right left.le]
      · have dir : a.start ≤ a.finish := (of_decide_eq_true heading).le
        simp [Run.left, min_eq_left dir]
    have inSlice : start.start < line := startEq.symm ▸ left
    have headAt : result.head? = some (move start) := by
      rw [headRead]
      by_cases touch : start.right = line
      · cases heading : start.forward
        · have hit := ((boundary_finish_iff firstOrder).2.mp ⟨touch, heading⟩).1
          exact (inSlice.ne hit).elim
        · simp [expandBoundaryRun, touch, heading, move]
      · simp [expandBoundaryRun, touch, move]
    have noFinish : a.start ∉ runs.map Run.finish := by
      have st := original.stations
      rw [stationAbscissas, aFirst] at st
      exact (List.nodup_cons.mp st).1
    have aIsStation : a.start ∈ stationAbscissas runs := by simp [stationAbscissas, aFirst]
    refine Or.inl ⟨start,inCore,inSlice,headAt,?_,?_⟩
    · intro s sm before eq
      obtain ⟨s₀,sm₀,sFinish,_⟩ := interiorFinish sm before
      exact noFinish (List.mem_map.mpr ⟨s₀,sm₀,sFinish.trans (eq.symm.trans startEq)⟩)
    · intro r rm m mm eq
      obtain ⟨r₀,rm₀,_,rfl⟩ := mem_slice.mp rm
      have old := List.mem_of_mem_filter (Run.clipped_marks r₀ 0 line ▸ mm)
      exact original.marks r₀ rm₀ m old ((eq.trans startEq).symm ▸ aIsStation)
  · have touch : start.right = line :=
      Nat.le_antisymm (within start inCore) (atCut ▸ le_max_left start.start start.finish)
    have direction : start.forward = false := by
      cases dir : start.forward
      · rfl
      · have atEnd := ((boundary_finish_iff firstOrder).1.mp ⟨touch,dir⟩).2
        exact (atEnd.ne atCut).elim
    have headAt : result.head? = some (cap start) := by
      rw [headRead]
      simp [expandBoundaryRun, touch, direction, cap]
    refine Or.inr ⟨start, by simp [ports, inCore, touch], direction, headAt, ?_⟩
    intro q qm qDir eq
    rcases matchOfEqualFar inCore (portSub.subset qm) eq with same | before | after
    · exact Bool.false_ne_true (direction.symm.trans (same ▸ qDir))
    · exact Bool.false_ne_true (direction.symm.trans (port_edge_directions valid within before).1)
    · exact noTail (port_edge_directions valid within after).2.2

/-- Cap a left slice whose horizontal conditions already hold.
The initial cap, when present, is unmatched. -/
theorem capLeftSlice_conditions_of_slice {runs : List Run} {line top : Nat}
    (checked : check runs = true) (valid : RunConditions (slice runs 0 line))
    (fresh : line ∉ stationAbscissas runs) (noLeft : ∀ r ∈ runs, r.left ≠ line)
    (bounded : ∀ r ∈ runs, r.height ≤ top)
    (margin : ∀ r ∈ slice runs 0 line, top + 1 + top < r.left)
    (hasPort : ∃ r ∈ slice runs 0 line, r.right = line) :
    RunConnections (capLeftSlice runs line top) ∧ RunConditions (capLeftSlice runs line top) := by
  exact capLeftSlice_conditions_of_connections (RunConnections.of_check checked) (RunConditions.of_check checked)
    valid fresh noLeft bounded margin hasPort

end MapFolding.RayDiagram

namespace MapFolding.RayDiagram

open ComponentAssembly

private def markCount (runs : List Run) : Nat := (runs.map (·.marks.length)).sum

/-- A separator guarantees the sliced runs satisfy their horizontal
checks, so the usual cap construction applies. -/
theorem capLeftSlice_conditions {runs : List Run} {line top : Nat}
    (checked : check runs = true) (separator : IsSeparator runs line)
    (fresh : line ∉ stationAbscissas runs) (noLeft : ∀ r ∈ runs, r.left ≠ line)
    (bounded : ∀ r ∈ runs, r.height ≤ top)
    (margin : ∀ r ∈ slice runs 0 line, top + 1 + top < r.left)
    (hasPort : ∃ r ∈ slice runs 0 line, r.right = line) :
    RunConnections (capLeftSlice runs line top) ∧ RunConditions (capLeftSlice runs line top) := by
  have zero : IsSeparator runs 0 := by
    intro r mem a b segment impossible
    omega
  exact capLeftSlice_conditions_of_slice checked ((RunConditions.of_check checked).slice zero separator)
    fresh noLeft bounded margin hasPort

private theorem word_length_add_one {runs : List Run} (nonempty : runs ≠ []) :
    (word runs).length + 1 = markCount runs + runs.length := by
  have sums (rs : List Run) : (rs.map (fun r => r.marks.length + 1)).sum = markCount rs + rs.length := by
    induction rs with
    | nil => rfl
    | cons r rest ih =>
      simp only [markCount, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
      omega
  exact (word_length_from_run_sizes nonempty).trans (sums runs)

private theorem left_slice_mark_savings_with_credit {runs : List Run} {line : Nat}
    (charge credit : Run → Nat)
    (pays : ∀ r ∈ runs, (r.clipped 0 line).marks.length +
      (if r.left < line ∧ line < r.right then 1 else 0) + credit r ≤ r.marks.length + charge r)
    (noRight : ∀ r ∈ runs, r.right ≠ line) :
    let core := slice runs 0 line
    markCount core + (core.filter fun r => r.right = line).length + (runs.map credit).sum ≤ markCount runs + (runs.map charge).sum := by
  induction runs with
  | nil => simp [slice, markCount]
  | cons r tail ih =>
    have neTail (s : Run) (sm : s ∈ tail) : s.right ≠ line := noRight s (List.mem_cons_of_mem _ sm)
    have fewer := ih (fun s sm => pays s (List.mem_cons_of_mem _ sm)) neTail
    let core := slice tail 0 line
    let kept := r.clipped 0 line
    have fewer : markCount core + (core.filter fun t => t.right = line).length + (tail.map credit).sum ≤ markCount tail + (tail.map charge).sum := fewer
    have cost := pays r List.mem_cons_self
    change kept.marks.length + _ + credit r ≤ r.marks.length + charge r at cost
    by_cases positive : max 0 r.left < min line r.right
    · have parts : slice (r :: tail) 0 line = kept :: core := by
        simp only [slice, List.filter_cons, positive, decide_true, ite_true, List.map_cons, core, kept]
      change markCount (slice (r :: tail) 0 line) + _ + _ ≤ _
      rw [parts]
      by_cases touch : kept.right = line
      · have right := (Run.clipped_bounds positive).2.1
        change kept.right = min line r.right at right
        have strict : line < r.right := by
          have different := noRight r List.mem_cons_self
          omega
        have left : r.left < line := (le_max_right _ _).trans_lt (positive.trans_le (min_le_left _ _))
        rw [ite_eq_left ⟨left, strict⟩] at cost
        simp only [List.filter_cons, touch, decide_true, ite_true, List.length_cons, markCount, List.map_cons,
          List.sum_cons] at fewer ⊢
        omega
      · simp only [List.filter_cons, touch, decide_false, Bool.false_eq_true, ite_false, markCount, List.map_cons, List.sum_cons] at fewer ⊢
        omega
    · have parts : slice (r :: tail) 0 line = core := by
        simp only [slice, core, List.filter_cons, positive, decide_false, Bool.false_eq_true, ite_false]
      change markCount (slice (r :: tail) 0 line) + _ + _ ≤ _
      rw [parts]
      simp only [markCount, List.map_cons, List.sum_cons] at fewer ⊢
      omega

private theorem left_slice_mark_savings_with_charge {runs : List Run} {line : Nat}
    (charge : Run → Nat)
    (pays : ∀ r ∈ runs, r.left < line ∧ line < r.right →
      (r.clipped 0 line).marks.length + 1 ≤ r.marks.length + charge r)
    (noRight : ∀ r ∈ runs, r.right ≠ line) :
    let core := slice runs 0 line
    markCount core + (core.filter fun r => r.right = line).length ≤ markCount runs + (runs.map charge).sum := by
  have saving := left_slice_mark_savings_with_credit charge (fun _ => 0) (fun r rm => by
    by_cases cross : r.left < line ∧ line < r.right
    · simpa [cross] using pays r rm cross
    · simp only [cross, ite_false, Nat.add_zero]
      rw [Run.clipped_marks]
      exact (List.length_filter_le _ _).trans (Nat.le_add_right _ _)) noRight
  simpa using saving

private theorem left_slice_mark_savings {runs : List Run} {line : Nat}
    (separator : IsSeparator runs line) (noRight : ∀ r ∈ runs, r.right ≠ line) :
    let core := slice runs 0 line
    markCount core + (core.filter fun r => r.right = line).length ≤ markCount runs := by
  have saving := left_slice_mark_savings_with_charge (fun _ => 0)
    (fun r mem cross => by
      simpa using clipped_mark_count_decreases separator mem cross) noRight
  simpa using saving

/-- Each added cap costs one junction. Each deleted mark saves one
junction and four units of the drawing-size budget. -/
theorem capLeftSlice_size_of_mark_savings_of_ordered {runs : List Run} {line top saved : Nat}
    (ordered : runs.all Run.wellOrdered = true) (fewer : markCount (slice runs 0 line) + saved ≤ markCount runs)
    (hasPort : ∃ r ∈ slice runs 0 line, r.right = line) :
    let ports := ((slice runs 0 line).filter fun r => r.right = line).length
    (word (capLeftSlice runs line top)).length + saved ≤ (word runs).length + ports ∧
      drawingSize (word (capLeftSlice runs line top)) + 4 * saved ≤ drawingSize (word runs) + ports := by
  let core := slice runs 0 line
  change markCount core + saved ≤ markCount runs at fewer
  let ports := core.filter fun r => r.right = line
  let height := boundaryCapHeight top
  let pairs := (leftSlicePortEdges runs line).map fun (a,b) => (height a, height b)
  let far (r : Run) := min (height r) (portMate pairs (height r))
  let move (r : Run) := r.moveRightBoundary line (boundaryPortX line top r)
  let cap (r : Run) := boundaryCap line top (far r) r
  let result := capLeftSlice runs line top
  have perm : (core.map move ++ ports.map cap).Perm result := insertBoundaryCaps_perm line top far core
  have count : result.length = core.length + ports.length := by
    have eq := perm.length_eq
    simpa only [List.length_append, List.length_map] using eq.symm
  have coreLen : core.length ≤ runs.length := by
    change ((runs.filter _).map _).length ≤ _
    rw [List.length_map]
    exact (List.length_filter_le _ _)
  have resultNonempty : result ≠ [] := by
    intro empty
    obtain ⟨r, rm, _⟩ := hasPort
    have rm : r ∈ core := rm
    have positive := List.length_pos_of_mem rm
    rw [empty, List.length_nil] at count
    omega
  have originalNonempty : runs ≠ [] := by
    obtain ⟨r, rm, _⟩ := hasPort
    obtain ⟨s, sm, _, _⟩ := mem_slice.mp rm
    exact List.ne_nil_of_mem sm
  have movesKeep : (core.map move).map (·.marks.length) = core.map (·.marks.length) := by
    rw [List.map_map]
    apply List.map_congr_left
    intro r rm
    obtain ⟨s, sm, positive, rfl⟩ := mem_slice.mp rm
    have ordered := Run.clipped_ordered (List.all_eq_true.mp ordered s
      sm) positive
    have within := (Run.clipped_bounds positive).2.1.trans_le (min_le_left _ _)
    have pos : line ≤ boundaryPortX line top (s.clipped 0 line) := by unfold boundaryPortX; omega
    exact congrArg List.length (moveRightBoundary_data ordered within pos).2.2.1
  have capsEmpty : ((ports.map cap).map (·.marks.length)).sum = 0 := by
    apply List.sum_eq_zero
    intro m mem
    obtain ⟨r, rm, rfl⟩ := List.mem_map.mp mem
    obtain ⟨s, _, rfl⟩ := List.mem_map.mp rm
    simp [cap]
  have marks : markCount result = markCount core := by
    have amounts := (perm.map fun r => r.marks.length).sum_eq
    simpa only [List.map_append, List.sum_append, movesKeep, capsEmpty, Nat.add_zero, markCount] using amounts.symm
  have sizeResult := word_length_add_one resultNonempty
  have sizeOld := word_length_add_one originalNonempty
  change (word result).length + saved ≤ (word runs).length + ports.length ∧
    drawingSize (word result) + 4 * saved ≤ drawingSize (word runs) + ports.length
  rw [count, marks] at sizeResult
  have length : (word result).length + saved ≤ (word runs).length + ports.length := by omega
  refine ⟨length, ?_⟩
  unfold drawingSize
  rw [word_ray_count, word_ray_count]
  change (word result).length + 3 * markCount result + 4 * saved ≤
    (word runs).length + 3 * markCount runs + ports.length
  rw [marks]
  omega

/-- Each added cap costs one junction. Each deleted mark saves one
junction and four units of the drawing-size budget. -/
theorem capLeftSlice_size_of_mark_savings {runs : List Run} {line top saved : Nat}
    (checked : check runs = true) (fewer : markCount (slice runs 0 line) + saved ≤ markCount runs)
    (hasPort : ∃ r ∈ slice runs 0 line, r.right = line) :
    let ports := ((slice runs 0 line).filter fun r => r.right = line).length
    (word (capLeftSlice runs line top)).length + saved ≤ (word runs).length + ports ∧
      drawingSize (word (capLeftSlice runs line top)) + 4 * saved ≤ drawingSize (word runs) + ports := by
  exact capLeftSlice_size_of_mark_savings_of_ordered (ordered_of_check checked) fewer hasPort

/-- Exceptional ports can be charged against the mark savings. -/
theorem capLeftSlice_size_with_charged_ports {runs : List Run} {line top : Nat}
    (ordered : runs.all Run.wellOrdered = true) (noRight : ∀ r ∈ runs, r.right ≠ line)
    (hasPort : ∃ r ∈ slice runs 0 line, r.right = line) (charge : Run → Nat)
    (pays : ∀ r ∈ runs, r.left < line ∧ line < r.right →
      (r.clipped 0 line).marks.length + 1 ≤ r.marks.length + charge r) :
    let ports := ((slice runs 0 line).filter fun r => r.right = line).length
    drawingSize (word (capLeftSlice runs line top)) + 3 * ports ≤
      drawingSize (word runs) + 4 * (runs.map charge).sum := by
  let ports := ((slice runs 0 line).filter fun r => r.right = line).length
  let credit := (runs.map charge).sum
  have pay := left_slice_mark_savings_with_charge charge pays noRight
  change markCount (slice runs 0 line) + ports ≤ markCount runs + credit at pay
  by_cases enough : credit ≤ ports
  · have fewer : markCount (slice runs 0 line) + (ports - credit) ≤ markCount runs := by omega
    have ⟨_, size⟩ := capLeftSlice_size_of_mark_savings_of_ordered (top := top) ordered fewer hasPort
    change drawingSize (word (capLeftSlice runs line top)) + 4 * (ports - credit) ≤
      drawingSize (word runs) + ports at size
    change drawingSize (word (capLeftSlice runs line top)) + 3 * ports ≤ drawingSize (word runs) + 4 * credit
    omega
  · have fewer : markCount (slice runs 0 line) + 0 ≤ markCount runs := by
      have each : ∀ r : Run, (r.clipped 0 line).marks.length ≤ r.marks.length := by
        intro r
        rw [Run.clipped_marks]
        exact List.length_filter_le _ _
      have all (rs : List Run) : markCount (slice rs 0 line) ≤ markCount rs := by
        induction rs with
        | nil => simp [slice, markCount]
        | cons r tail ih =>
          have tailEq : slice (r :: tail) 0 line = slice [r] 0 line ++ slice tail 0 line := by
            change slice ([r] ++ tail) 0 line = _
            simp only [slice, List.filter_append, List.map_append]
          rw [tailEq]
          by_cases positive : max 0 r.left < min line r.right
          · simp only [slice, List.filter_cons, positive, decide_true, ite_true, List.filter_nil,
              List.map_cons, List.map_nil, List.cons_append, List.nil_append, markCount, List.sum_cons]
            exact Nat.add_le_add (each r) ih
          · simp only [slice, List.filter_cons, positive, decide_false, Bool.false_eq_true, ite_false,
              List.filter_nil, List.map_nil, List.nil_append, markCount, List.map_cons, List.sum_cons]
            exact ih.trans (Nat.le_add_left _ _)
      simpa only [Nat.add_zero] using all runs
    have ⟨_, size⟩ := capLeftSlice_size_of_mark_savings_of_ordered (top := top) ordered fewer hasPort
    change drawingSize (word (capLeftSlice runs line top)) + 4 * 0 ≤ drawingSize (word runs) + ports at size
    change drawingSize (word (capLeftSlice runs line top)) + 3 * ports ≤ drawingSize (word runs) + 4 * credit
    omega

/-- At a separator every capped port pays for itself with its removed
boundary ray. The capped word saves three units per such port. -/
theorem capLeftSlice_size {runs : List Run} {line top : Nat}
    (checked : check runs = true) (separator : IsSeparator runs line)
    (noRight : ∀ r ∈ runs, r.right ≠ line)
    (hasPort : ∃ r ∈ slice runs 0 line, r.right = line) :
    let ports := ((slice runs 0 line).filter fun r => r.right = line).length
    (word (capLeftSlice runs line top)).length ≤ (word runs).length ∧
      drawingSize (word (capLeftSlice runs line top)) + 3 * ports ≤ drawingSize (word runs) := by
  obtain ⟨length, size⟩ := capLeftSlice_size_of_mark_savings (top := top) checked
    (left_slice_mark_savings separator noRight) hasPort
  refine ⟨?_, ?_⟩ <;> omega

/-- With one possibly unmarked boundary port, capping still reduces
the drawing size as long as at least two ports meet the cut. -/
theorem capLeftSlice_size_of_one_unmarked_port {runs : List Run} {line top : Nat} {exception : Run}
    (checked : check runs = true) (noRight : ∀ r ∈ runs, r.right ≠ line)
    (marked : ∀ r ∈ runs, r ≠ exception → r.left < line ∧ line < r.right →
      ∃ ray, (line, ray) ∈ r.marks)
    (many : 2 ≤ ((slice runs 0 line).filter fun r => r.right = line).length) :
    drawingSize (word (capLeftSlice runs line top)) + 2 ≤ drawingSize (word runs) := by
  let charge (r : Run) : Nat := if r = exception then 1 else 0
  have limit (rs : List Run) (h : rs.Nodup) : (rs.map charge).sum ≤ 1 := by
    induction rs with
    | nil => simp
    | cons r tail ih =>
      obtain ⟨absent, rest⟩ := List.nodup_cons.mp h
      by_cases same : r = exception
      · subst r
        have none : tail.map charge = tail.map (fun _ => 0) := by
          apply List.map_congr_left
          intro s sm
          have different : s ≠ exception := fun eq => absent (eq ▸ sm)
          simp [charge, different]
        simp [charge, none]
      · simpa [charge, same] using ih rest
  have pays (r : Run) (mem : r ∈ runs) (cross : r.left < line ∧ line < r.right) :
      (r.clipped 0 line).marks.length + 1 ≤ r.marks.length + charge r := by
    by_cases eq : r = exception
    · rw [Run.clipped_marks]
      simpa [charge, eq] using Nat.add_le_add_right (List.length_filter_le _ r.marks) 1
    · obtain ⟨color, mark⟩ := marked r mem eq cross
      obtain ⟨pre, post, split⟩ := List.append_of_mem mark
      let keep (m : RayMatching.Mark) := decide (0 < m.1) && decide (m.1 < line)
      rw [Run.clipped_marks, split, List.filter_append, List.length_append, List.length_append,
        List.filter_cons, show (decide (0 < (line, color).1) && decide ((line, color).1 < line)) = false by simp]
      simp only [Bool.false_eq_true, ite_false, List.length_cons, charge, eq]
      have left := List.length_filter_le keep pre
      have right := List.length_filter_le keep post
      change (pre.filter keep).length + (post.filter keep).length + 1 ≤ pre.length + (post.length + 1) + 0
      omega
  have saved := left_slice_mark_savings_with_charge charge pays noRight
  have limit := limit _ (heights_nodup_of_check checked).of_map
  have port : ∃ r ∈ slice runs 0 line, r.right = line := by
    obtain ⟨r, mem⟩ := List.exists_mem_of_ne_nil _
      (List.length_pos_iff.mp (Nat.zero_lt_of_lt many))
    obtain ⟨inSlice, equal⟩ := List.mem_filter.mp mem
    exact ⟨r, inSlice, of_decide_eq_true equal⟩
  have fewer : markCount (slice runs 0 line) +
      (((slice runs 0 line).filter fun r => r.right = line).length - 1) ≤ markCount runs := by omega
  have ⟨_, bound⟩ := capLeftSlice_size_of_mark_savings (top := top) checked fewer port
  omega


/-- A further mark of a crossing run pays for an auxiliary ray even
when the cut itself has only two ports. -/
theorem capLeftSlice_size_of_far_mark {runs : List Run} {line top : Nat} {r : Run} {mark : RayMatching.Mark}
    (checked : check runs = true) (separator : IsSeparator runs line)
    (noRight : ∀ s ∈ runs, s.right ≠ line)
    (rm : r ∈ runs) (crossing : r.left < line ∧ line < r.right)
    (far : mark ∈ r.marks) (beyond : line < mark.1) :
    let ports := ((slice runs 0 line).filter fun r => r.right = line).length
    drawingSize (word (capLeftSlice runs line top)) + 3 * ports + 4 ≤ drawingSize (word runs) := by
  let credit (s : Run) : Nat := if s = r then 1 else 0
  have paid (s : Run) (sm : s ∈ runs) : (s.clipped 0 line).marks.length +
      (if s.left < line ∧ line < s.right then 1 else 0) + credit s ≤ s.marks.length := by
    by_cases same : s = r
    · subst s
      obtain ⟨ray, atLine⟩ := markAt_of_separator_crossing separator rm crossing
      let keep (m : RayMatching.Mark) := decide (0 < m.1) && decide (m.1 < line)
      let removed := r.marks.filter fun m => !keep m
      have atCut : (line, ray) ∈ removed := by simp [removed, keep, atLine]
      have atFar : mark ∈ removed := by simp [removed, keep, far, beyond.not_gt]
      have different : (line, ray) ≠ mark := fun eq => beyond.ne (congrArg Prod.fst eq)
      have sub : { (line, ray), mark } ⊆ removed.toFinset := by
        intro m hm
        rcases Finset.mem_insert.mp hm with eq | eq
        · exact List.mem_toFinset.mpr (eq ▸ atCut)
        · exact List.mem_toFinset.mpr (Finset.mem_singleton.mp eq ▸ atFar)
      have many : 2 ≤ removed.length := by
        simpa [different] using (Finset.card_le_card sub).trans (List.toFinset_card_le removed)
      have length : r.marks.length = (r.clipped 0 line).marks.length + removed.length := by
        rw [Run.clipped_marks]
        exact List.length_eq_length_filter_add keep
      rw [ite_eq_left crossing]
      simp only [credit, ite_true]
      omega
    · by_cases hit : s.left < line ∧ line < s.right
      · simpa [hit, credit, same] using clipped_mark_count_decreases separator sm hit
      · simp only [hit, ite_false, credit, same, Nat.add_zero, Run.clipped_marks]
        exact List.length_filter_le _ _
  have saving := left_slice_mark_savings_with_credit (fun _ => 0) credit
    (fun s sm => Nat.le_trans (paid s sm) (Nat.le_refl _)) noRight

  have one : 1 ≤ (runs.map credit).sum := List.le_sum_of_mem (List.mem_map.mpr ⟨r, rm, by simp [credit]⟩)
  have width : max 0 r.left < min line r.right := by omega
  have port : ∃ s ∈ slice runs 0 line, s.right = line :=
    ⟨r.clipped 0 line, mem_slice.mpr ⟨r, rm, width, rfl⟩,
      (Run.clipped_bounds width).2.1.trans (min_eq_left crossing.2.le)⟩
  let ports := (slice runs 0 line).filter fun s => s.right = line
  have fewer : markCount (slice runs 0 line) + (ports.length + 1) ≤ markCount runs := by
    change markCount (slice runs 0 line) + ports.length + (runs.map credit).sum ≤
      markCount runs + (runs.map fun _ => (0 : Nat)).sum at saving
    simp at saving
    omega
  have ⟨_, size⟩ := capLeftSlice_size_of_mark_savings (top := top) checked fewer port
  change drawingSize (word (capLeftSlice runs line top)) + 4 * (ports.length + 1) ≤
    drawingSize (word runs) + ports.length at size
  change drawingSize (word (capLeftSlice runs line top)) + 3 * ports.length + 4 ≤ drawingSize (word runs)
  omega

end MapFolding.RayDiagram

namespace MapFolding.RayDiagram

open ComponentAssembly

/-- Normalize a capped traversal of a checked left slice. -/
theorem exists_checked_capLeftSlice_of_connections {runs : List Run} {line top : Nat}
    (original : RunConnections runs) (conditions : RunConditions runs) (valid : RunConditions (slice runs 0 line))
    (fresh : line ∉ stationAbscissas runs)
    (noLeft : ∀ r ∈ runs, r.left ≠ line)
    (bounded : ∀ r ∈ runs, r.height ≤ top)
    (margin : ∀ r ∈ slice runs 0 line, top + 1 + top < r.left)
    (hasPort : ∃ r ∈ slice runs 0 line, r.right = line) :
    ∃ bound, check (orientRight (capLeftSlice runs line top) bound) = true ∧
      ∀ r ∈ capLeftSlice runs line top, ∀ p ∈ r.points, p ≤ bound := by
  classical
  let raw := capLeftSlice runs line top
  let bound := (abscissas raw).toFinset.sup id
  have within (r : Run) (rm : r ∈ raw) (x : Nat) (mem : x ∈ r.points) : x ≤ bound :=
    Finset.le_sup (f := id) (List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨r,rm,mem⟩))
  have nonempty : raw ≠ [] := by
    intro empty
    obtain ⟨r, rm, _⟩ := hasPort
    let pairs := (leftSlicePortEdges runs line).map
      (fun (a,b) => (boundaryCapHeight top a, boundaryCapHeight top b))
    let far (r : Run) := min (boundaryCapHeight top r) (portMate pairs (boundaryCapHeight top r))
    have perm := insertBoundaryCaps_perm line top far (slice runs 0 line)
    change List.Perm _ raw at perm
    have moved : r.moveRightBoundary line (boundaryPortX line top r) ∈
        (slice runs 0 line).map (fun t => t.moveRightBoundary line (boundaryPortX line top t)) :=
      List.mem_map.mpr ⟨r, rm, rfl⟩
    have present := perm.mem_iff.mp (List.mem_append_left _ moved)
    simp [empty] at present
  obtain ⟨path, conditions⟩ :=
    capLeftSlice_conditions_of_connections original conditions valid fresh noLeft bounded margin hasPort
  exact ⟨bound, check_orientRight within path conditions nonempty, within⟩

/-- Normalize a capped traversal of a checked left slice. -/
theorem exists_checked_capLeftSlice_of_valid_slice {runs : List Run} {line top : Nat}
    (checked : check runs = true) (valid : RunConditions (slice runs 0 line))
    (fresh : line ∉ stationAbscissas runs)
    (noLeft : ∀ r ∈ runs, r.left ≠ line)
    (bounded : ∀ r ∈ runs, r.height ≤ top)
    (margin : ∀ r ∈ slice runs 0 line, top + 1 + top < r.left)
    (hasPort : ∃ r ∈ slice runs 0 line, r.right = line) :
    ∃ bound, check (orientRight (capLeftSlice runs line top) bound) = true ∧
      ∀ r ∈ capLeftSlice runs line top, ∀ p ∈ r.points, p ≤ bound := by
  exact exists_checked_capLeftSlice_of_connections (RunConnections.of_check checked) (RunConditions.of_check checked)
    valid fresh noLeft bounded margin hasPort

/-- The normalized cap traversal is checked and strictly smaller
whenever at least one ray meets the clipping boundary. -/
theorem exists_checked_capLeftSlice {runs : List Run} {line top : Nat}
    (checked : check runs = true) (separator : IsSeparator runs line)
    (fresh : line ∉ stationAbscissas runs)
    (noLeft : ∀ r ∈ runs, r.left ≠ line) (noRight : ∀ r ∈ runs, r.right ≠ line)
    (bounded : ∀ r ∈ runs, r.height ≤ top)
    (margin : ∀ r ∈ slice runs 0 line, top + 1 + top < r.left)
    (hasPort : ∃ r ∈ slice runs 0 line, r.right = line) :
    ∃ bound, check (orientRight (capLeftSlice runs line top) bound) = true ∧
      drawingSize (word (orientRight (capLeftSlice runs line top) bound)) < drawingSize (word runs) := by
  have zero : IsSeparator runs 0 := by
    intro r mem a b segment impossible
    omega
  obtain ⟨bound, valid, _⟩ := exists_checked_capLeftSlice_of_valid_slice checked
    ((RunConditions.of_check checked).slice zero separator) fresh noLeft bounded margin hasPort
  have ⟨_, size⟩ := capLeftSlice_size (top := top) checked separator noRight hasPort
  have ports : (((slice runs 0 line).filter fun r => r.right = line).length) > 0 := by
    obtain ⟨r,rm,hit⟩ := hasPort
    exact List.length_pos_of_mem (a := r) (by simp [rm, hit])
  refine ⟨bound, valid, ?_⟩
  rw [word_orientRight]
  omega

end MapFolding.RayDiagram

namespace MapFolding.RayDiagram

open RayMatching

/-- Every mark of a capped left slice comes from a retained original
run at the same height and with the same abscissa and color. -/
theorem capLeftSlice_mark_origin_of_ordered {runs : List Run} {line top : Nat}
    (ordered : runs.all Run.wellOrdered = true)
    {r : Run} (member : r ∈ capLeftSlice runs line top) {m : Mark} (mark : m ∈ r.marks) :
    ∃ old ∈ runs, r.height = old.height ∧ m ∈ old.marks := by
  let core := slice runs 0 line
  let pairs := (leftSlicePortEdges runs line).map (fun (a,b) => (boundaryCapHeight top a,boundaryCapHeight top b))
  let far (r : Run) := min (boundaryCapHeight top r) (portMate pairs (boundaryCapHeight top r))
  let move (r : Run) := r.moveRightBoundary line (boundaryPortX line top r)
  let cap (r : Run) := boundaryCap line top (far r) r
  have perm : (core.map move ++ (core.filter fun r => r.right = line).map cap).Perm (capLeftSlice runs line top) :=
    insertBoundaryCaps_perm line top far core
  rcases List.mem_append.mp (perm.mem_iff.mpr member) with left | screen
  · obtain ⟨s, sm, rfl⟩ := List.mem_map.mp left
    obtain ⟨old, orig, positive, rfl⟩ := mem_slice.mp sm
    have order := Run.clipped_ordered (List.all_eq_true.mp ordered old orig) positive
    have within := (Run.clipped_bounds positive).2.1.trans_le (min_le_left _ _)
    have extend : line ≤ boundaryPortX line top (old.clipped 0 line) := by unfold boundaryPortX; omega
    have read := (moveRightBoundary_data order within extend).2.2.1
    exact ⟨old, orig, Run.clipped_height _ _ _, List.mem_of_mem_filter ((Run.clipped_marks old 0 line) ▸ (read ▸ mark))⟩
  · obtain ⟨s, _, rfl⟩ := List.mem_map.mp screen
    change m ∈ (boundaryCap line top (far s) s).marks at mark
    simp at mark

theorem capLeftSlice_mark_origin {runs : List Run} {line top : Nat} (checked : check runs = true)
    {r : Run} (member : r ∈ capLeftSlice runs line top) {m : Mark} (mark : m ∈ r.marks) :
    ∃ old ∈ runs, r.height = old.height ∧ m ∈ old.marks :=
  capLeftSlice_mark_origin_of_ordered (ordered_of_check checked) member mark

/-- Normalizing a capped traversal preserves the colors of its marks
and reflects their coordinates when it reflects the drawing. -/
theorem orientRight_mark_origin {runs : List Run} {bound : Nat} {r : Run}
    (member : r ∈ orientRight runs bound) {m : Mark} (mark : m ∈ r.marks) :
    let coord (p : Nat) := if (runs.head?.map Run.forward).getD false then p else bound - p
    ∃ old ∈ runs, r.height = old.height ∧ ∃ a ∈ old.marks, m = (coord a.1, a.2) := by
  by_cases heading : (runs.head?.map Run.forward).getD false = true
  · have source : r ∈ runs := by simpa [orientRight, heading] using member
    exact ⟨r, source, rfl, m, mark, by simp [heading]⟩
  · obtain ⟨s, sm, rfl⟩ := List.mem_map.mp (by simpa [orientRight, heading] using member)
    change m ∈ s.marks.map _ at mark
    obtain ⟨a, am, rfl⟩ := List.mem_map.mp mark
    exact ⟨s, sm, rfl, a, am, by simp only [heading]; rfl⟩

end MapFolding.RayDiagram

namespace MapFolding.RayDiagram

/-- Each run crossing the line contributes exactly one left-slice port. -/
theorem leftSlice_port_count {runs : List Run} {line : Nat}
    (noRight : ∀ r ∈ runs, r.right ≠ line) :
    ((slice runs 0 line).filter fun r => r.right = line).length =
      (runs.filter fun r => r.left < line && line < r.right).length := by
  unfold slice
  rw [List.filter_map, List.length_map, List.filter_filter]
  apply congrArg List.length
  apply List.filter_congr
  intro r mem
  change (decide ((r.clipped 0 line).right = line) && decide (max 0 r.left < min line r.right)) =
    (decide (r.left < line) && decide (line < r.right))
  have no := noRight r mem
  by_cases positive : max 0 r.left < min line r.right
  · rw [(Run.clipped_bounds positive).2.1]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    omega
  · have rejected : ¬ (r.left < line ∧ line < r.right) := fun ⟨lo,hi⟩ =>
      positive (by rw [Nat.zero_max]; exact lt_min lo (lo.trans hi))
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true, decide_eq_true_eq, positive, and_false, rejected]

end MapFolding.RayDiagram

namespace MapFolding.RayDiagram

open GluingCandidate

/-- If the far cap endpoints lie before an earlier cut, capping the
right boundary creates no new station at that cut. -/
theorem capLeftSlice_endpoints_away {runs : List Run} {left right top : Nat}
    (checked : check runs = true) (fresh : left ∉ stationAbscissas runs)
    (apart : left < right) (room : top + 1 + top < left) :
    ∀ r ∈ capLeftSlice runs right top, r.start ≠ left ∧ r.finish ≠ left := by
  let core := slice runs 0 right
  let ports := core.filter fun r => r.right = right
  let pairs := (leftSlicePortEdges runs right).map (fun (a,b) => (boundaryCapHeight top a, boundaryCapHeight top b))
  let far (r : Run) := min (boundaryCapHeight top r) (portMate pairs (boundaryCapHeight top r))
  let move (r : Run) := r.moveRightBoundary right (boundaryPortX right top r)
  let cap (r : Run) := boundaryCap right top (far r) r
  have perm : (core.map move ++ ports.map cap).Perm (capLeftSlice runs right top) :=
    insertBoundaryCaps_perm right top far core
  intro r rm
  rcases List.mem_append.mp (perm.mem_iff.mpr rm) with retained | artificial
  · obtain ⟨s, sm, rfl⟩ := List.mem_map.mp retained
    obtain ⟨old, mem, width, rfl⟩ := mem_slice.mp sm
    obtain ⟨xs, hs, _, _, _, draw⟩ := exists_indexed_drawing_of_check checked
    obtain ⟨p, _, starts, finishes⟩ := drawWord_run_endpoints (draw.symm ▸ mem)
    have startsMem : old.start ∈ stationAbscissas runs := by
      rw [starts, ← congrArg stationAbscissas draw, drawWord_stations]
      exact List.mem_map_of_mem (mem_stationIndices_iff.mpr (firstRunGap_isStation p))
    have finishesMem : old.finish ∈ stationAbscissas runs := by
      rw [finishes, ← congrArg stationAbscissas draw, drawWord_stations]
      exact List.mem_map_of_mem (mem_stationIndices_iff.mpr (lastRunGap_isStation p))
    have ⟨before, after⟩ := clipped_left_endpoints width
    have outward : right ≤ boundaryPortX right top (old.clipped 0 right) := by unfold boundaryPortX; omega
    change (if (old.clipped 0 right).start = right then _ else _) ≠ left ∧
      (if (old.clipped 0 right).finish = right then _ else _) ≠ left
    refine ⟨?_, ?_⟩
    · rw [before]
      split
      · omega
      · have no : old.start ≠ left := fun eq => fresh (eq ▸ startsMem)
        omega
    · rw [after]
      split
      · omega
      · have no : old.finish ≠ left := fun eq => fresh (eq ▸ finishesMem)
        omega
  · obtain ⟨s, _, rfl⟩ := List.mem_map.mp artificial
    have below : far s < left := by dsimp [far, boundaryCapHeight]; omega
    have beyond : right ≤ boundaryPortX right top s := by unfold boundaryPortX; omega
    obtain ⟨first, last, _, _, _⟩ := boundaryCap_bounds s (below.trans apart)
    change min (cap s).start (cap s).finish = far s at first
    change max (cap s).start (cap s).finish = boundaryPortX right top s at last
    constructor <;> omega

end MapFolding.RayDiagram
