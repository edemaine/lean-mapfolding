import MapFolding.ThreeRayCapsBoundary

/-! Validity and connector checks for `leftThreePortCap`. -/

namespace MapFolding.RayDiagram

open RayMatching ThreeRayCapsInternal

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

namespace ThreeRayCapsInternal

theorem joins_of_clear {runs : List Run} {a b : Run}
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

end ThreeRayCapsInternal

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

namespace ThreeRayCapsInternal

set_option maxHeartbeats 550000 in
/-- Close three right-boundary ports of a clipped path. The first two
ports are linked by caps and the third receives a terminal cap, leaving
all previously retained stations distinct. -/
theorem check_leftThreePortCap {pre middle : List Run} {a b c : Run} {line top : Nat}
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

end ThreeRayCapsInternal

end MapFolding.RayDiagram
