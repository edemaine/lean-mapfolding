import MapFolding.ShortcutExteriorOrders

/-! Enclose the exterior of a return with two temporary runs. -/

namespace MapFolding.RayDiagram

open RayMatching

/-- Two unmarked caps over a staggered exterior preserve the run
conditions. The lower cap screens every exterior marker from the
higher cap. -/
theorem exterior_cap_run_conditions
    {pre post : List Run} {a b : Run} {level : Nat}
    (conditions : RunConditions (pre ++ a :: b :: post))
    (nearPositive : 0 < b.start) (staggered : b.start < a.finish)
    (positive : ∀ r ∈ pre ++ a :: b :: post, 0 < r.left)
    (low : ∀ r ∈ pre ++ a :: b :: post, r.height < level)
    (markBound : ∀ r ∈ pre ++ a :: b :: post, ∀ m ∈ r.marks, m.1 ≤ b.start) :
    let high : Run := ⟨a.finish, 0, level + 1, []⟩
    let cap : Run := ⟨0, b.start, level, []⟩
    RunConditions (pre ++ a :: high :: cap :: b :: post) := by
  let core := pre ++ a :: b :: post
  let high : Run := ⟨a.finish, 0, level + 1, []⟩
  let cap : Run := ⟨0, b.start, level, []⟩
  let lower := pre ++ a :: cap :: b :: post
  let capped := pre ++ a :: high :: cap :: b :: post
  have highPositive := nearPositive.trans staggered
  have capOrdered : cap.wellOrdered = true := by
    simp [cap, Run.wellOrdered, Run.points, Run.forward, nearPositive]
  have highOrdered : high.wellOrdered = true := by
    simp [high, Run.wellOrdered, Run.points, Run.forward, highPositive]
  have capBounds : cap.left = 0 ∧ cap.right = b.start := by simp [cap, Run.left, Run.right]
  have capSegments : cap.segments = [(0, b.start)] := by
    simp [cap, Run.segments, Run.points, Run.forward, nearPositive]
  have capChecks : ChecksAgainst cap core := by
    refine ⟨capOrdered, by simp [cap], ?_⟩
    intro l r seg covered
    rw [capSegments, List.mem_singleton] at seg
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj seg
    obtain ⟨s, mem, _, atZero, _⟩ := (constrained_iff ..).mp covered 0 le_rfl nearPositive
    exact ((positive s mem).not_ge atZero).elim
  have lowOrder : RunConditions lower := by
    have insert := RunConditions.insert_highest_iff (before := pre ++ [a]) (after := b :: post)
      (top := cap) (by simpa only [List.append_assoc, List.singleton_append] using low)
    rw [List.append_assoc, List.singleton_append, List.append_assoc, List.singleton_append] at insert
    exact insert.mpr ⟨conditions, capChecks⟩
  have capMem : cap ∈ lower := by simp [lower]
  have lowerMem {r : Run} (mem : r ∈ lower) : r = cap ∨ r ∈ core := by
    simp only [lower, core, List.mem_append, List.mem_cons] at mem ⊢
    tauto
  have upperChecks : ChecksAgainst high lower := by
    refine ⟨highOrdered, by simp [high], ?_⟩
    intro l r seg covered
    simp only [visibleBalance]
    apply List.sum_eq_zero
    intro value mem
    obtain ⟨s, sm, rfl⟩ := List.mem_map.mp mem
    rcases lowerMem sm with rfl | orig
    · simp [cap, balanceWhere, balance]
    · have noVisible (m : Mark) (mm : m ∈ s.marks) : visible lower s high m.1 = false := by
        have hides : cap.covers m.1 = true := by
          simp [Run.covers, capBounds.1, capBounds.2, markBound s orig m mm]
        have blocks : lower.any (fun between =>
            s.height < between.height && between.height < high.height && between.covers m.1) = true :=
          List.any_eq_true.mpr ⟨cap, capMem, by simp [cap, high, low s orig, hides]⟩
        simp [visible, blocks]
      have empty : s.marks.filter (fun m => l < m.1 && m.1 < r && visible lower s high m.1) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro m mm
        simp [noVisible m mm]
      simp [balanceWhere, empty, balance]
  have raise (s : Run) (sm : s ∈ lower) : s.height < high.height := by
    rcases lowerMem sm with rfl | orig
    · exact Nat.lt_succ_self _
    · exact (low s orig).trans (Nat.lt_succ_self _)
  have insert := RunConditions.insert_highest_iff (before := pre ++ [a]) (after := cap :: b :: post)
    (top := high) (by simpa only [List.append_assoc, List.singleton_append] using raise)
  rw [List.append_assoc, List.singleton_append, List.append_assoc, List.singleton_append] at insert
  exact insert.mpr ⟨lowOrder, upperChecks⟩

/-- The two exterior caps join the staggered crossing runs while
leaving all other connectors and stations valid. -/
theorem check_exterior_with_caps
    {pre post : List Run} {a b : Run} {level : Nat}
    (conditions : RunConditions (pre ++ a :: b :: post))
    (heading : ((pre ++ a :: b :: post).head?.map Run.forward).getD false = true)
    (aForward : a.forward = true) (bBackward : b.forward = false) (rise : a.height < b.height)
    (nearPositive : 0 < b.start) (staggered : b.start < a.finish)
    (positive : ∀ r ∈ pre ++ a :: b :: post, 0 < r.left)
    (low : ∀ r ∈ pre ++ a :: b :: post, r.height < level)
    (short : ∀ r ∈ pre ++ post, r.right < b.start)
    (markBound : ∀ r ∈ pre ++ a :: b :: post, ∀ m ∈ r.marks, m.1 < b.start)
    (stations : (stationAbscissas (pre ++ a :: b :: post)).Nodup)
    (fresh : b.start ∉ stationAbscissas (pre ++ a :: b :: post))
    (clear : ∀ r ∈ pre ++ a :: b :: post, ∀ m ∈ r.marks, m.1 ∉ stationAbscissas (pre ++ a :: b :: post))
    (prefixJoins : ∀ u v, (u,v) ∈ (pre ++ [a]).zip (pre ++ [a]).tail →
      joins (pre ++ a :: b :: post) u v = true)
    (suffixJoins : ∀ u v, (u,v) ∈ (b :: post).zip post →
      joins (pre ++ a :: b :: post) u v = true) :
    let high : Run := ⟨a.finish, 0, level + 1, []⟩
    let cap : Run := ⟨0, b.start, level, []⟩
    check (pre ++ a :: high :: cap :: b :: post) = true := by
  let core := pre ++ a :: b :: post
  let high : Run := ⟨a.finish, 0, level + 1, []⟩
  let cap : Run := ⟨0, b.start, level, []⟩
  let capped := pre ++ a :: high :: cap :: b :: post
  have capChecks := exterior_cap_run_conditions conditions nearPositive staggered positive low
    (fun r rMem m mMem => (markBound r rMem m mMem).le)
  have splitMem {r : Run} (mem : r ∈ capped) : r = high ∨ r = cap ∨ r ∈ core := by
    simp only [capped, core, List.mem_append, List.mem_cons] at mem ⊢
    tauto
  let leftStations := ((pre.head?.map Run.start).getD a.start) :: pre.map Run.finish ++ [a.finish]
  let rightStations := (b :: post).map Run.finish
  have before : stationAbscissas core = leftStations ++ rightStations := by
    cases pre <;> simp [core, stationAbscissas, leftStations, rightStations]
  have after : stationAbscissas capped = leftStations ++ [0,b.start] ++ rightStations := by
    cases pre <;> simp [capped, stationAbscissas, leftStations, rightStations, high, cap]
  have oldPositive (t : Nat) (mem : t ∈ stationAbscissas core) : 0 < t := by
    rw [stationAbscissas] at mem
    rcases List.mem_append.mp mem with head | finish
    · cases eq : core with
      | nil => simp [eq] at head
      | cons r rest =>
        have rMem : r ∈ core := eq ▸ List.mem_cons_self
        have atStart : t = r.start := by simpa [eq] using head
        exact atStart ▸ (positive r rMem).trans_le (min_le_left _ _)
    · obtain ⟨r, rm, rfl⟩ := List.mem_map.mp finish
      exact (positive r rm).trans_le (min_le_right _ _)
  have perm : (stationAbscissas capped).Perm ([0,b.start] ++ stationAbscissas core) := by
    rw [before, after, List.append_assoc]
    have p : (leftStations ++ [0,b.start]).Perm ([0,b.start] ++ leftStations) := List.perm_append_comm
    simpa only [List.append_assoc] using p.append_right rightStations
  have capsStations : (stationAbscissas capped).Nodup := by
    apply perm.nodup_iff.mpr
    rw [List.nodup_append]
    refine ⟨by simp [nearPositive.ne], stations, ?_⟩
    intro t extra u old eq
    subst u
    simp only [List.mem_cons, List.not_mem_nil, or_false] at extra
    rcases extra with rfl | rfl
    · exact (Nat.lt_irrefl _ (oldPositive _ old))
    · exact fresh old
  have capMarks (r : Run) (mem : r ∈ capped) (m : Mark) (marked : m ∈ r.marks) :
      m.1 ∉ stationAbscissas capped := by
    rcases splitMem mem with rfl | rfl | original
    · exact (List.not_mem_nil marked).elim
    · exact (List.not_mem_nil marked).elim
    intro station
    rcases List.mem_append.mp (perm.mem_iff.mp station) with extra | old
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at extra
      rcases extra with atZero | near
      · have rOrd := List.all_eq_true.mp conditions.ordered r original
        exact (r.mark_inside rOrd marked).1.pos.ne' atZero
      · exact (markBound r original m marked).ne near
    · exact clear r original m marked old
  have aMem : a ∈ core := by simp [core]
  have bMem : b ∈ core := by simp [core]
  have highDir : high.forward = false := by simp [high, Run.forward]
  have capDir : cap.forward = true := decide_eq_true nearPositive
  have highBounds : high.left = 0 ∧ high.right = a.finish := by simp [high, Run.left, Run.right]
  have capBounds : cap.left = 0 ∧ cap.right = b.start := by simp [cap, Run.left, Run.right]
  have bRight : b.right = b.start := max_eq_left (Nat.le_of_not_gt (of_decide_eq_false bBackward))
  have keepJoin (u v : Run) (um : u ∈ core) (vm : v ∈ core)
      (valid : joins core u v = true) : joins capped u v = true := by
    simp only [joins, Bool.and_eq_true] at valid ⊢
    refine ⟨valid.1, List.all_eq_true.mpr ?_⟩
    intro s sm
    have noHigh : ¬ high.height < max u.height v.height :=
      not_lt_of_ge ((max_le (low u um).le (low v vm).le).trans (Nat.le_succ _))
    have noCap : ¬ cap.height < max u.height v.height := not_lt_of_ge (max_le (low u um).le (low v vm).le)
    rcases splitMem sm with rfl | rfl | old
    · simp [noHigh]
    · simp [noCap]
    · exact List.all_eq_true.mp valid.2 s old
  have firstJoin : joins capped a high = true := by
    have taller : a.height < high.height := (low a aMem).trans (Nat.lt_succ_self _)
    simp only [joins, show high.start = a.finish from rfl, beq_self_eq_true, aForward, highDir,
      Bool.true_and, Bool.and_eq_true, List.all_eq_true]
    refine ⟨by decide, ?_⟩
    intro r rm
    rw [min_eq_left taller.le, max_eq_right taller.le]
    rcases splitMem rm with rfl | rfl | old
    · simp
    · simp [Run.covers, capBounds.2, staggered.not_ge]
    · rcases List.mem_append.mp old with preMem | rest
      · have noCover := (short r (List.mem_append_left _ preMem)).trans staggered
        simp [Run.covers, noCover.not_ge]
      · rcases List.mem_cons.mp rest with rfl | rest
        · simp
        · rcases List.mem_cons.mp rest with rfl | postMem
          · simp [Run.covers, bRight, staggered.not_ge]
          · have noCover := (short r (List.mem_append_right _ postMem)).trans staggered
            simp [Run.covers, noCover.not_ge]
  have middleJoin : joins capped high cap = true := by
    simp only [joins, highDir, capDir, show high.finish = cap.start from rfl,
      beq_self_eq_true, Bool.true_and, Bool.and_eq_true, List.all_eq_true]
    refine ⟨by decide, ?_⟩
    intro r rm
    rcases splitMem rm with rfl | rfl | old
    · simp [cap, high]
    · simp [cap, high]
    · simp [cap, high, (low r old).not_gt]
  have lastJoin : joins capped cap b = true := by
    have higher : b.height < cap.height := low b bMem
    simp only [joins, capDir, bBackward, show cap.finish = b.start from rfl, beq_self_eq_true,
      Bool.true_and, Bool.and_eq_true, List.all_eq_true]
    refine ⟨by decide, ?_⟩
    intro r rm
    rw [min_eq_right higher.le, max_eq_left higher.le]
    rcases splitMem rm with rfl | rfl | old
    · simp [high, cap]
    · simp
    · rcases List.mem_append.mp old with preMem | rest
      · simp [Run.covers, (short r (List.mem_append_left _ preMem)).not_ge]
      · rcases List.mem_cons.mp rest with rfl | rest
        · simp [rise.not_gt]
        · rcases List.mem_cons.mp rest with rfl | postMem
          · simp
          · simp [Run.covers, (short r (List.mem_append_right _ postMem)).not_ge]
  have capsJoins (u v : Run) (edge : (u,v) ∈ capped.zip capped.tail) : joins capped u v = true := by
    rw [show capped = pre ++ a :: high :: cap :: b :: post from rfl, zip_tail_at_crossing] at edge
    rcases List.mem_append.mp edge with prefixEdge | rest
    · have inCore (r : Run) (rm : r ∈ pre ++ [a]) : r ∈ core := by
        rcases List.mem_append.mp rm with early | red
        · exact List.mem_append_left _ early
        · obtain rfl := List.mem_singleton.mp red
          exact aMem
      exact keepJoin u v (inCore u (List.of_mem_zip prefixEdge).1)
        (inCore v (List.mem_of_mem_tail (List.of_mem_zip prefixEdge).2)) (prefixJoins u v prefixEdge)
    · simp only [List.tail_cons, List.zip_cons_cons, List.mem_cons] at rest
      rcases rest with leading | second | third | remaining
      · exact (Prod.mk.inj leading).1.symm ▸ (Prod.mk.inj leading).2.symm ▸ firstJoin
      · exact (Prod.mk.inj second).1.symm ▸ (Prod.mk.inj second).2.symm ▸ middleJoin
      · exact (Prod.mk.inj third).1.symm ▸ (Prod.mk.inj third).2.symm ▸ lastJoin
      · have inCore (r : Run) (rm : r ∈ b :: post) : r ∈ core :=
          List.mem_append_right _ (List.mem_cons_of_mem _ rm)
        exact keepJoin u v (inCore u (List.of_mem_zip remaining).1)
          (inCore v (List.mem_cons_of_mem _ (List.of_mem_zip remaining).2)) (suffixJoins u v remaining)
  have capHeading : (capped.head?.map Run.forward).getD false = true := by
    cases pre <;> simpa [capped] using heading
  exact (RunConnections.mk capsStations capsJoins capMarks).check capChecks capHeading

/-- Move only the right endpoint of a run. -/
def Run.extendRight (r : Run) (p : Nat) : Run :=
  r.reindex (fun x => if x = r.right then p else x) id

private theorem reindex_x_comp (r : Run) (f g : Nat → Nat) :
    (r.reindex f id).reindex g id = r.reindex (g ∘ f) id := by
  simp [Run.reindex, Function.comp_def, List.map_map]
  intros
  rfl

private theorem reindex_x_agree (r : Run) {f g : Nat → Nat}
    (eq : ∀ p ∈ r.points, f p = g p) : r.reindex f id = r.reindex g id := by
  have first : f r.start = g r.start := eq _ List.mem_cons_self
  have last : f r.finish = g r.finish := eq _ (by simp [Run.points])
  have marks : (r.reindex f id).marks = (r.reindex g id).marks := by
    change r.marks.map (fun m => (f m.1,m.2)) = r.marks.map (fun m => (g m.1,m.2))
    apply List.map_congr_left
    intro m mem
    rw [eq _ (by simp [Run.points, List.mem_map_of_mem mem])]
  cases r
  simp only [Run.reindex, id_eq] at first last marks ⊢
  rw [first, last, marks]

private theorem reflectRun_left (r : Run) (p : Nat) :
    (r.reindex (p - ·) id).left = p - r.right := by
  change min (p - r.start) (p - r.finish) = p - max r.start r.finish
  rcases le_total r.start r.finish with le | ge
  · rw [max_eq_right le, min_eq_right (Nat.sub_le_sub_left le p)]
  · rw [max_eq_left ge, min_eq_left (Nat.sub_le_sub_left ge p)]

/-- Extending a rightmost run into an empty interval preserves the
horizontal checks. -/
theorem RunConditions.extend_rightmost {pre post : List Run} {r : Run} {p : Nat}
    (valid : RunConditions (pre ++ r :: post)) (outward : r.right < p)
    (rightmost : ∀ s ∈ pre ++ post, s.right ≤ r.right) :
    RunConditions (pre ++ r.extendRight p :: post) := by
  let reflect (t : Nat) := p - t
  let reflected (s : Run) := s.reindex reflect id
  let pivot := reflected r
  let changed := pivot.extendLeft 0
  let move (t : Nat) := if t = pivot.left then 0 else t
  have within (s : Run) (mem : s ∈ pre ++ r :: post) (x : Nat) (hx : x ∈ s.points) : x ≤ p := by
    have hi := (s.point_between_edges (List.all_eq_true.mp valid.ordered s mem) hx).2
    have bound : s.right ≤ r.right := by
      rcases List.mem_append.mp mem with before | later
      · exact rightmost s (List.mem_append_left _ before)
      · rcases List.mem_cons.mp later with rfl | after
        · rfl
        · exact rightmost s (List.mem_append_right _ after)
    exact (hi.trans bound).trans outward.le
  have reflectedValid := valid.reflect_horizontal within
  have leftmost (s : Run) (mem : s ∈ pre.map reflected ++ post.map reflected) : pivot.left ≤ s.left := by
    rw [← List.map_append] at mem
    obtain ⟨t, tm, rfl⟩ := List.mem_map.mp mem
    simp only [pivot, reflected, reflect, reflectRun_left]
    exact Nat.sub_le_sub_left (rightmost t tm) _
  have positive : 0 < pivot.left := by
    simpa only [pivot, reflected, reflect, reflectRun_left] using Nat.sub_pos_of_lt outward
  have extended : RunConditions (pre.map reflected ++ changed :: post.map reflected) := by
    apply RunConditions.extend_leftmost _ positive leftmost
    simpa only [reflected, reflect, List.map_append, List.map_cons, pivot] using reflectedValid
  have mapPoints (s : Run) (f : Nat → Nat) :
      (s.reindex f id).points = s.points.map f := by
    simp [Run.reindex, Run.points, List.map_map, Function.comp_def]
    intros
    rfl
  have reverseWithin (s : Run) (mem : s ∈ pre.map reflected ++ changed :: post.map reflected)
      (x : Nat) (hx : x ∈ s.points) : x ≤ p := by
    have small (q : Run) (v : Nat) (present : v ∈ (reflected q).points) : v ≤ p := by
      rw [show (reflected q).points = q.points.map reflect from mapPoints q reflect] at present
      obtain ⟨t, _, rfl⟩ := List.mem_map.mp present
      exact Nat.sub_le p t
    rcases List.mem_append.mp mem with front | tail
    · obtain ⟨q, _, rfl⟩ := List.mem_map.mp front
      exact small q x hx
    · rcases List.mem_cons.mp tail with rfl | rear
      · rw [show changed.points = pivot.points.map move from mapPoints pivot move] at hx
        obtain ⟨t, tm, rfl⟩ := List.mem_map.mp hx
        by_cases atEdge : t = pivot.left
        · simp [move, atEdge]
        · simpa only [move, ite_eq_right atEdge] using small r t tm
      · obtain ⟨q, _, rfl⟩ := List.mem_map.mp rear
        exact small q x hx
  have restored := extended.reflect_horizontal reverseWithin
  have undo (s : Run) (mem : s ∈ pre ++ r :: post) : reflected (reflected s) = s := by
    change (s.reindex reflect id).reindex reflect id = s
    rw [reindex_x_comp]
    have same : s.reindex (reflect ∘ reflect) id = s.reindex id id := by
      apply reindex_x_agree
      intro x hx
      dsimp [reflect]
      have hxle := within s mem x hx
      omega
    rw [same]
    cases s with
    | mk start finish height marks =>
      change Run.mk start finish height (marks.map (fun m => (m.1, m.2))) = Run.mk start finish height marks
      have marksEq : marks.map (fun (m : Mark) => (m.1,m.2)) = marks := by
        conv_rhs => rw [← List.map_id marks]
        exact List.map_congr_left (fun m _ => rfl)
      rw [marksEq]
  have moved : reflected changed = r.extendRight p := by
    change ((r.reindex reflect id).reindex move id).reindex reflect id = _
    rw [reindex_x_comp, reindex_x_comp]
    apply reindex_x_agree
    intro x hx
    have hxle := within r (List.mem_append_right _ List.mem_cons_self) x hx
    dsimp [reflect, move, Run.extendRight]
    have l : pivot.left = p - r.right := reflectRun_left r p
    rw [l]
    have edge : p - x = p - r.right ↔ x = r.right := by omega
    by_cases same : x = r.right
    · simp [same]
    · have different := mt edge.mp same
      simp [same, different, Nat.sub_sub_self hxle]
  have before : (pre.map reflected).map reflected = pre := by
    rw [List.map_map]
    calc
      _ = pre.map id := List.map_congr_left (fun s sm => undo s (List.mem_append_left _ sm))
      _ = pre := List.map_id _
  have after : (post.map reflected).map reflected = post := by
    rw [List.map_map]
    calc
      _ = post.map id := List.map_congr_left (fun s sm => undo s (List.mem_append_right _ (List.mem_cons_of_mem _ sm)))
      _ = post := List.map_id _
  change RunConditions ((pre.map reflected ++ changed :: post.map reflected).map reflected) at restored
  rwa [List.map_append, List.map_cons, before, after, moved] at restored

private theorem zip_tail_snoc {α : Type} (xs : List α) (z : α) :
    (xs ++ [z]).zip (xs ++ [z]).tail =
      xs.zip xs.tail ++ xs.getLast?.toList.map (fun x => (x,z)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases xs with
    | nil => rfl
    | cons y ys => simpa only [List.cons_append, List.tail_cons, List.zip_cons_cons,
        List.getLast?_cons_cons] using congrArg (List.cons (x,y)) ih

/-- Replace the single turn of a clipped exterior with two enclosing
runs by extending its lower joining endpoint one unit. -/
theorem check_exterior_caps_of_clipped
    {pre post : List Run} {a b : Run} {line level : Nat}
    (checked : check (pre ++ a :: b :: post) = true)
    (aForward : a.forward = true) (bBackward : b.forward = false) (rise : a.height < b.height)
    (aEnd : a.finish = line) (bStart : b.start = line)
    (positive : ∀ r ∈ pre ++ a :: b :: post, 0 < r.left)
    (low : ∀ r ∈ pre ++ a :: b :: post, r.height < level)
    (short : ∀ r ∈ pre ++ post, r.right < line) :
    let high : Run := ⟨line + 1, 0, level + 1, []⟩
    let cap : Run := ⟨0, line, level, []⟩
    check (pre ++ {a with finish := line + 1} :: high :: cap :: b :: post) = true := by
  let core := pre ++ a :: b :: post
  let start : Run := {a with finish := line + 1}
  let moved := pre ++ start :: b :: post
  have aMem : a ∈ core := List.mem_append_right _ List.mem_cons_self
  have bMem : b ∈ core := by simp [core]
  have travel : a.start < a.finish := of_decide_eq_true aForward
  have travel' : start.start < start.finish := by
    change a.start < line + 1
    omega
  have leftB : b.finish ≤ b.start := Nat.le_of_not_gt (of_decide_eq_false bBackward)
  have aRight : a.right = line := (max_eq_right travel.le).trans aEnd
  have bRight : b.right = line := (max_eq_left leftB).trans bStart
  have leftSame : start.left = a.left := (min_eq_left travel'.le).trans (min_eq_left travel.le).symm
  have rOrd := ordered_of_check checked
  have aMarks : ∀ m ∈ a.marks, m.1 < line := by
    intro m mm
    exact aRight ▸ (a.mark_inside (List.all_eq_true.mp rOrd a aMem) mm).2
  have choose : a.extendRight (line + 1) = start := by
    have marks : (a.extendRight (line + 1)).marks = a.marks := by
      change a.marks.map (fun m => (if m.1 = a.right then line + 1 else m.1,m.2)) = a.marks
      conv_rhs => rw [← List.map_id a.marks]
      exact List.map_congr_left (fun m mm => by simp [aRight, (aMarks m mm).ne])
    have begin : a.start ≠ a.right := by rw [aRight, ← aEnd]; exact travel.ne
    have finish : a.finish = a.right := aEnd.trans aRight.symm
    change Run.mk (if a.start = a.right then line + 1 else a.start)
      (if a.finish = a.right then line + 1 else a.finish) a.height (a.extendRight (line + 1)).marks = start
    rw [ite_eq_right begin, ite_eq_left finish, marks]
  have rightmost (r : Run) (mem : r ∈ pre ++ b :: post) : r.right ≤ a.right := by
    rw [aRight]
    rcases List.mem_append.mp mem with inPre | later
    · exact (short r (List.mem_append_left _ inPre)).le
    · rcases List.mem_cons.mp later with rfl | inPost
      · exact bRight.le
      · exact (short r (List.mem_append_right _ inPost)).le
  have conditions : RunConditions moved := by
    have old := RunConditions.of_check checked
    have reindex := old.extend_rightmost (pre := pre) (post := b :: post)
      (show a.right < line + 1 by rw [aRight]; omega) rightmost
    simpa only [choose] using reindex
  have source (r : Run) (mem : r ∈ moved) : ∃ s ∈ core, s.height = r.height ∧ s.marks = r.marks ∧ s.left = r.left := by
    rcases List.mem_append.mp mem with early | rest
    · exact ⟨r, List.mem_append_left _ early, rfl, rfl, rfl⟩
    · rcases List.mem_cons.mp rest with rfl | late
      · exact ⟨a, aMem, rfl, rfl, leftSame.symm⟩
      · exact ⟨_, List.mem_append_right _ (List.mem_cons_of_mem _ late), rfl, rfl, rfl⟩
  have marksBound (r : Run) (mem : r ∈ moved) (m : Mark) (marked : m ∈ r.marks) : m.1 < line := by
    obtain ⟨s, sm, _, marks, _⟩ := source r mem
    have inside := (s.mark_inside (List.all_eq_true.mp rOrd s sm) (marks.symm ▸ marked)).2
    have bounds : s.right ≤ line := by
      rcases List.mem_append.mp sm with before | rest
      · exact (short s (List.mem_append_left _ before)).le
      · rcases List.mem_cons.mp rest with rfl | late
        · exact aRight.le
        · rcases List.mem_cons.mp late with rfl | after
          · exact bRight.le
          · exact (short s (List.mem_append_right _ after)).le
    exact inside.trans_le bounds
  have oldPath := RunConnections.of_check checked
  let shift (t : Nat) := if t = line then line + 1 else t
  have preEnds : (pre.map Run.finish).map shift = pre.map Run.finish := by
    rw [List.map_map]
    exact List.map_congr_left (fun s sm => by
      have lt := (le_max_right s.start s.finish).trans_lt (short s (List.mem_append_left _ sm))
      simp [shift, lt.ne])
  have bFinish : b.finish < line :=
    (Nat.lt_of_le_of_ne leftB (b.start_ne_finish (List.all_eq_true.mp rOrd b bMem)).symm).trans_eq bStart
  have postEnds : (post.map Run.finish).map shift = post.map Run.finish := by
    rw [List.map_map]
    exact List.map_congr_left (fun s sm => by
      have lt := (le_max_right s.start s.finish).trans_lt (short s (List.mem_append_right _ sm))
      simp [shift, lt.ne])
  have changedStations : stationAbscissas moved = (stationAbscissas core).map shift := by
    have eq (r : Run) (rs : List Run) : stationAbscissas (pre ++ r :: rs) =
        (pre.head?.map Run.start).getD r.start :: (pre.map Run.finish ++ r.finish :: rs.map Run.finish) := by
      cases pre <;> simp [stationAbscissas]
    rw [show moved = pre ++ start :: b :: post from rfl, show core = pre ++ a :: b :: post from rfl,
      eq, eq]
    simp only [List.map_cons, List.map_append, preEnds, postEnds, aEnd]
    have firstEq (r : Run) (rm : pre.head? = some r) : r.start < line := by
      have rm' := List.mem_of_mem_head? rm
      exact (le_max_left r.start r.finish).trans_lt (short r (List.mem_append_left _ rm'))
    cases hp : pre.head?
    · simp [shift, start, bFinish.ne, (travel.trans_eq aEnd).ne]
    · simp [shift, start, bFinish.ne, (firstEq _ hp).ne]
  have coreBound (t : Nat) (mem : t ∈ stationAbscissas core) : t ≤ line := by
    rw [stationAbscissas] at mem
    have rBound (s : Run) (sm : s ∈ core) : s.right ≤ line := by
      rcases List.mem_append.mp sm with early | rest
      · exact (short s (List.mem_append_left _ early)).le
      · rcases List.mem_cons.mp rest with rfl | late
        · exact aRight.le
        · exact aRight ▸ rightmost s (List.mem_append_right _ late)
    rcases List.mem_append.mp mem with before | after
    · cases shape : core with
      | nil => simp [shape] at before
      | cons r rest =>
        have eq : t = r.start := by simpa [shape] using before
        exact eq ▸ (le_max_left _ _).trans (rBound r (shape ▸ List.mem_cons_self))
    · obtain ⟨s, sourceMem, atEq⟩ := List.mem_map.mp after
      exact atEq ▸ (le_max_right _ _).trans (rBound s sourceMem)
  have diffStations : (stationAbscissas moved).Nodup := by
    rw [changedStations]
    apply List.Nodup.map_on _ oldPath.stations
    intro p pm q qm eq
    have pLe := coreBound p pm
    have qLe := coreBound q qm
    by_cases pe : p = line <;> by_cases qe : q = line <;> simp [shift, pe, qe] at eq <;> omega
  have fresh : line ∉ stationAbscissas moved := by
    rw [changedStations]
    intro mem
    obtain ⟨x, _, eq⟩ := List.mem_map.mp mem
    by_cases hx : x = line <;> simp [shift, hx] at eq
  have clear (r : Run) (mem : r ∈ moved) (m : Mark) (marked : m ∈ r.marks) :
      m.1 ∉ stationAbscissas moved := by
    obtain ⟨s, sm, _, marks, _⟩ := source r mem
    rw [changedStations]
    intro mem
    obtain ⟨x, xm, eq⟩ := List.mem_map.mp mem
    by_cases same : x = line
    · have cannot := marksBound r (show r ∈ moved from by assumption) m marked
      simp [shift, same] at eq
      omega
    · have old := oldPath.marks s sm m (marks.symm ▸ marked)
      simp [shift, same] at eq
      exact old (eq ▸ xm)
  have coverage (x : Nat) (hx : x ≤ line) : start.covers x = a.covers x := by
    have right : start.right = line + 1 := max_eq_right travel'.le
    simp [Run.covers, leftSame, right, aRight, hx, hx.trans (Nat.le_succ _)]
  have joinsSame (u v : Run) (atX : u.finish ≤ line) : joins moved u v = joins core u v := by
    have levelSame : start.height = a.height := rfl
    simp [joins, moved, core, coverage _ atX, levelSame]
  have prefixOld (u v : Run) (edge : (u,v) ∈ (pre ++ [a]).zip (pre ++ [a]).tail) :
      joins core u v = true := oldPath.connectors u v (by
        rw [zip_tail_at_crossing (left := pre) (right := b :: post) (m := a)]
        exact List.mem_append_left _ edge)
  have frontJoins (u v : Run) (edge : (u,v) ∈ (pre ++ [start]).zip (pre ++ [start]).tail) :
      joins moved u v = true := by
    rw [zip_tail_snoc] at edge
    rcases List.mem_append.mp edge with early | atEnd
    · have um := (List.of_mem_zip early).1
      rw [joinsSame u v ((le_max_right _ _).trans (short u (List.mem_append_left _ um)).le)]
      exact prefixOld u v (by rw [zip_tail_snoc]; exact List.mem_append_left _ early)
    · obtain ⟨s, sm, pair⟩ := List.mem_map.mp atEnd
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj pair
      have um : s ∈ pre := List.mem_of_mem_getLast? (Option.mem_def.mpr (Option.mem_toList.mp sm))
      have asOld : joins moved s start = joins moved s a := by
        have forward : start.forward = true := decide_eq_true travel'
        have sameHeight : start.height = a.height := rfl
        have sameStart : start.start = a.start := rfl
        simp only [joins, sameStart, sameHeight, forward, aForward]
      rw [asOld, joinsSame _ _ ((le_max_right _ _).trans (short s (List.mem_append_left _ um)).le)]
      exact prefixOld s a (by
        rw [zip_tail_snoc]
        exact List.mem_append_right _ (List.mem_map_of_mem sm))
  have backJoins (u v : Run) (edge : (u,v) ∈ (b :: post).zip post) : joins moved u v = true := by
    have um := (List.of_mem_zip edge).1
    have uFinish : u.finish ≤ line := by
      rcases List.mem_cons.mp um with rfl | late
      · exact leftB.trans_eq bStart
      · exact (le_max_right _ _).trans (short u (List.mem_append_right _ late)).le
    rw [joinsSame u v uFinish]
    exact oldPath.connectors u v (by
      rw [zip_tail_at_crossing (left := pre) (right := b :: post) (m := a)]
      exact List.mem_append_right _ (List.mem_cons_of_mem _ edge))
  have heading : (moved.head?.map Run.forward).getD false = true := by
    have h := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp checked).1).1
    simp only [simpleCenterline, Bool.and_eq_true] at h
    have begins := h.1.1.1.1.1.2
    cases pre
    · exact decide_eq_true travel'
    · simpa [moved] using begins
  have startForward : start.forward = true := decide_eq_true travel'
  have lower (r : Run) (rm : r ∈ moved) : r.height < level := by
    obtain ⟨s, sm, heights, _, _⟩ := source r rm
    exact heights ▸ low s sm
  have leftPositive (r : Run) (rm : r ∈ moved) : 0 < r.left := by
    obtain ⟨s, sm, _, _, left⟩ := source r rm
    exact left ▸ positive s sm
  have expanded := check_exterior_with_caps conditions heading startForward bBackward rise
    (by rw [bStart]; have al := positive a aMem; have le := min_le_right a.start a.finish; omega)
    (by rw [bStart]; exact Nat.lt_succ_self _) leftPositive lower
    (fun r rm => bStart.symm ▸ short r rm) (fun r rm m mm => bStart.symm ▸ marksBound r rm m mm)
    diffStations (bStart.symm ▸ fresh) clear frontJoins backJoins
  simpa only [bStart, start] using expanded

private theorem word_split_at_turn (pre post : List Run) (a b : Run) :
    word (pre ++ a :: b :: post) = word (pre ++ [a]) ++
      (if b.height < a.height then Junction.east else .west) :: word (b :: post) := by
  induction pre with
  | nil => simp [word]
  | cons x xs ih =>
    cases xs with
    | nil => simp only [List.cons_append, List.nil_append, word, List.append_assoc]
    | cons y ys =>
      simp only [List.cons_append, word, List.append_assoc] at ih ⊢
      rw [ih]

/-- The enclosing runs contribute three turns between the same exterior
words. -/
theorem word_of_exterior_caps {pre post : List Run} {a b : Run} {line level : Nat}
    (aLow : a.height < level) (bLow : b.height < level) :
    let high : Run := ⟨line + 1, 0, level + 1, []⟩
    let cap : Run := ⟨0, line, level, []⟩
    word (pre ++ {a with finish := line + 1} :: high :: cap :: b :: post) =
      word (pre ++ [a]) ++ .west :: .east :: .east :: word (b :: post) := by
  let start : Run := {a with finish := line + 1}
  let high : Run := ⟨line + 1, 0, level + 1, []⟩
  let cap : Run := ⟨0, line, level, []⟩
  change word (pre ++ start :: high :: cap :: b :: post) = _
  have first : ¬ high.height < start.height := not_lt_of_ge (aLow.le.trans (Nat.le_succ _))
  have same (ps : List Run) : word (ps ++ [start]) = word (ps ++ [a]) := by
    induction ps with
    | nil => rfl
    | cons r rest ih =>
      cases rest with
      | nil => rfl
      | cons q tail =>
        simp only [List.cons_append, word, List.append_assoc] at ih ⊢
        rw [ih]
  have rest : word (high :: cap :: b :: post) = .east :: .east :: word (b :: post) := by
    change (if level < level + 1 then Junction.east else .west) ::
      (if b.height < level then .east else .west) :: word (b :: post) = _
    simp [bLow]
  rw [word_split_at_turn, same, ite_eq_right first, rest]

/-- The capped exterior is checked and has fewer rays. Its word
is no longer, and is shorter when there is an intermediate run. -/
theorem checked_capped_right_exterior_of_ray_count
    {pre middle post : List Run} {a b : Run} {line bound level : Nat}
    (checked : check (pre ++ a :: (middle ++ b :: post)) = true)
    (bounded : ∀ r ∈ pre ++ a :: (middle ++ b :: post), r.right ≤ bound)
    (positive : ∀ r ∈ pre ++ a :: (middle ++ b :: post), 0 < r.left)
    (low : ∀ r ∈ pre ++ a :: (middle ++ b :: post), r.height < level)
    (aCross : a.left < line ∧ line < a.right) (bCross : b.left < line ∧ line < b.right)
    (apart : ∀ r ∈ pre ++ middle ++ post, r.right < line ∨ line < r.left)
    (separator : IsSeparator (pre ++ a :: (middle ++ b :: post)) line)
    (fresh : line ∉ stationAbscissas (pre ++ a :: (middle ++ b :: post)))
    (goRight : a.forward = true) (rise : a.height < b.height) :
    let full := pre ++ a :: (middle ++ b :: post)
    let inside := slice full line bound
    let aOut := a.clipped 0 line
    let bOut := b.clipped 0 line
    let high : Run := ⟨line + 1, 0, level + 1, []⟩
    let cap : Run := ⟨0, line, level, []⟩
    let capped := pre ++ {aOut with finish := line + 1} :: high :: cap :: bOut :: post
    let columns (rs : List Run) := (Segment.all rs).map (fun s => (s.height, s.traversalEndpoints))
    check capped = true ∧ (word capped).length ≤ (word full).length ∧
    (middle ≠ [] → (word capped).length < (word full).length) ∧
    (word capped).countP Junction.switchWalls + 2 ≤ (word full).countP Junction.switchWalls ∧
    ∃ (before after : List Junction) (enter leave : Junction)
      (early back : List (Nat × Nat × Nat)) (p : Nat),
      enter.switchWalls = true ∧ leave.switchWalls = true ∧
      word full = before ++ enter :: (word inside ++ leave :: after) ∧
      word capped = before ++ .west :: .east :: .east :: after ∧
      columns full = (early ++ [(a.height,p,line)]) ++ columns inside ++ back ∧
      columns capped = (early ++ [(a.height,p,line + 1)]) ++
        [(high.height,line + 1,0), (cap.height,0,line)] ++ back ∧
      early.length = before.length ∧ p < line ∧
      ∀ c ∈ (early ++ [(a.height,p,line)]) ++ back, 0 < c.2.1 ∧ c.2.1 ≤ line ∧ 0 < c.2.2 ∧ c.2.2 ≤ line := by
  let full := pre ++ a :: (middle ++ b :: post)
  let inside := slice full line bound
  let aOut := a.clipped 0 line
  let bOut := b.clipped 0 line
  let high : Run := ⟨line + 1, 0, level + 1, []⟩
  let cap : Run := ⟨0, line, level, []⟩
  let moved : Run := {aOut with finish := line + 1}
  let capped := pre ++ moved :: high :: cap :: bOut :: post
  let columns (rs : List Run) := (Segment.all rs).map (fun s => (s.height, s.traversalEndpoints))
  let data (r : Run) := (r.points.zip r.points.tail).map (r.height, ·)
  have dataEq (rs : List Run) : columns rs = rs.flatMap data := Segment.all_traversalData rs
  obtain ⟨opposite, beforeAfter, _⟩ := runs_on_sides_of_two_crossings checked aCross bCross apart
  have endsLeft : b.forward = false := by
    cases dir : b.forward
    · rfl
    · exact (opposite (goRight.trans dir.symm)).elim
  have outer (r : Run) (rm : r ∈ pre ++ post) : r.right < line := by
    simpa only [goRight, ↓reduceIte] using beforeAfter r rm
  have sepZero : IsSeparator full 0 := by intro r rm l h seg cuts; exact Nat.not_lt_zero _ cuts.1
  have horizontal := (RunConditions.of_check checked).slice sepZero separator
  obtain ⟨outsideCheck, shape⟩ := check_slice_outside_excursion_of_conditions checked bounded
    aCross bCross apart fresh (by simpa only [goRight, ↓reduceIte] using horizontal)
  have outsideValid : check (pre ++ aOut :: bOut :: post) = true := by
    simp only [goRight, ↓reduceIte] at outsideCheck shape
    rwa [← shape]
  have aLevel : aOut.height = a.height := Run.clipped_height a 0 line
  have bLevel : bOut.height = b.height := Run.clipped_height b 0 line
  have aOriginal : a ∈ full := by simp [full]
  have bOriginal : b ∈ full := by simp [full]
  have aPositive : max 0 a.left < min line a.right := by simpa [min_eq_left aCross.2.le] using aCross.1
  have bPositive : max 0 b.left < min line b.right := by simpa [min_eq_left bCross.2.le] using bCross.1
  have aDir : aOut.forward = true := (Run.clipped_bounds aPositive).2.2.trans goRight
  have bDir : bOut.forward = false := (Run.clipped_bounds bPositive).2.2.trans endsLeft
  have aEnd : aOut.finish = line := by
    simp only [aOut, Run.clipped, goRight, ↓reduceIte, min_eq_left aCross.2.le]
  have bStart : bOut.start = line := by
    simp only [bOut, Run.clipped, endsLeft, Bool.false_eq_true, ↓reduceIte, min_eq_left bCross.2.le]
  have bounds (r : Run) (mem : r ∈ pre ++ aOut :: bOut :: post) : 0 < r.left ∧ r.height < level := by
    rcases List.mem_append.mp mem with early | rest
    · have old : r ∈ full := List.mem_append_left _ early
      exact ⟨positive r old, low r old⟩
    · rcases List.mem_cons.mp rest with rfl | more
      · have l : aOut.left = a.left := (Run.clipped_bounds aPositive).1.trans (Nat.zero_max _)
        exact ⟨l.symm ▸ positive a aOriginal, aLevel.symm ▸ low a aOriginal⟩
      · rcases List.mem_cons.mp more with rfl | late
        · have l : bOut.left = b.left := (Run.clipped_bounds bPositive).1.trans (Nat.zero_max _)
          exact ⟨l.symm ▸ positive b bOriginal, bLevel.symm ▸ low b bOriginal⟩
        · have old : r ∈ full := by simp [full, late]
          exact ⟨positive r old, low r old⟩
  have validCaps : check capped = true := check_exterior_caps_of_clipped outsideValid aDir bDir (by rwa [aLevel,bLevel])
    aEnd bStart (fun r rm => (bounds r rm).1) (fun r rm => (bounds r rm).2) outer
  obtain ⟨before, after, enter, leave, enterRay, leaveRay, read, _, front, back, fullData, offset, extent,
    ⟨wordLeft, wordRight, dataLeft, dataRight⟩, _⟩ :=
    word_of_slice_inside_right_excursion checked bounded aCross bCross apart separator goRight
  have cappedWord : word capped = before ++ .west :: .east :: .east :: after := by
    have readCap := word_of_exterior_caps (pre := pre) (post := post) (line := line)
      ((bounds aOut (by simp)).2) ((bounds bOut (by simp)).2)
    change word capped = _ at readCap
    rwa [wordLeft, wordRight] at readCap
  have insideShape : inside = a.clipped line bound :: (middle ++ [b.clipped line bound]) :=
    slice_inside_right_excursion checked bounded aCross bCross apart goRight
  have size := word_length_from_run_sizes (runs := inside) (by rw [insideShape]; simp)
  have enough : (word inside).length ≥ 1 := by
    conv at size =>
      rhs
      rw [insideShape]
      simp only [List.map_cons, List.map_append, List.sum_append, List.sum_cons]
    omega
  have more (runs : middle ≠ []) : (word inside).length ≥ 2 := by
    have midCount : 0 < (middle.map (fun r => r.marks.length + 1)).sum := by
      cases middle <;> simp_all
    conv at size =>
      rhs
      rw [insideShape]
      simp only [List.map_cons, List.map_append, List.sum_append, List.sum_cons]
    omega
  change word full = before ++ enter :: (word inside ++ leave :: after) at read
  have noLonger : (word capped).length ≤ (word full).length := by
    rw [read, cappedWord]
    simp only [List.length_append, List.length_cons]
    omega
  have smaller (runs : middle ≠ []) : (word capped).length < (word full).length := by
    have minimum := more runs
    rw [read, cappedWord]
    simp only [List.length_append, List.length_cons]
    omega
  have fewerRays : (word capped).countP Junction.switchWalls + 2 ≤ (word full).countP Junction.switchWalls := by
    rw [read, cappedWord]
    simp only [List.countP_append, List.countP_cons, enterRay, leaveRay, ↓reduceIte]
    simp only [Junction.switchWalls, Bool.false_eq_true, ↓reduceIte]
    omega
  let firstPoints := aOut.start :: aOut.marks.map Prod.fst
  have firstNonempty : firstPoints ≠ [] := List.cons_ne_nil _ _
  let p := firstPoints.getLast firstNonempty
  let prior := firstPoints.dropLast
  have endPoints : firstPoints = prior ++ [p] := (List.dropLast_append_getLast firstNonempty).symm
  let initialData := ((prior ++ [p]).zip (prior ++ [p]).tail).map (a.height, ·)
  let early := pre.flatMap data ++ initialData
  have pointsOld : aOut.points = prior ++ p :: [line] := by
    change firstPoints ++ [aOut.finish] = _
    rw [endPoints, aEnd, List.append_assoc]
    rfl
  have pointsNew : moved.points = prior ++ p :: [line + 1] := by
    change firstPoints ++ [line + 1] = _
    rw [endPoints, List.append_assoc]
    rfl
  have fromOld : data aOut = initialData ++ [(a.height,p,line)] := by
    rw [show data aOut = (aOut.points.zip aOut.points.tail).map (aOut.height, ·) from rfl,
      pointsOld, zip_tail_at_crossing]
    simp only [List.map_append, aLevel, initialData, List.tail_cons, List.zip_cons_cons, List.zip_nil_right,
      List.map_cons, List.map_nil]
  have fromMoved : data moved = initialData ++ [(a.height,p,line + 1)] := by
    rw [show data moved = (moved.points.zip moved.points.tail).map (moved.height, ·) from rfl,
      pointsNew, zip_tail_at_crossing]
    have levelEq : moved.height = a.height := aLevel
    simp only [List.map_append, levelEq, initialData, List.tail_cons, List.zip_cons_cons, List.zip_nil_right,
      List.map_cons, List.map_nil]
  have frontShape : front = early ++ [(a.height,p,line)] := by
    change columns (pre ++ [aOut]) = front at dataLeft
    rw [← dataLeft, dataEq]
    simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, fromOld, early,
      List.append_assoc]
  have backShape : back = (bOut :: post).flatMap data := by
    change columns (bOut :: post) = back at dataRight
    rw [← dataRight, dataEq]
  have total : columns capped = (early ++ [(a.height,p,line + 1)]) ++
      [(high.height,line + 1,0), (cap.height,0,line)] ++ back := by
    rw [backShape, dataEq]
    have highData : data high = [(high.height,line+1,0)] := rfl
    have capData : data cap = [(cap.height,0,line)] := rfl
    simp only [capped, List.flatMap_append, List.flatMap_cons, fromMoved, highData, capData,
      early, List.append_assoc, List.cons_append, List.nil_append]
  have pMember : p ∈ firstPoints := List.getLast_mem firstNonempty
  have pShort : p < line := by
    rcases List.mem_cons.mp pMember with eq | nearMark
    · have travel := of_decide_eq_true aDir
      change aOut.start < aOut.finish at travel
      rwa [aEnd, ← eq] at travel
    · obtain ⟨m, mem, atP⟩ := List.mem_map.mp nearMark
      rw [show aOut.marks = a.marks.filter (fun m => 0 < m.1 && m.1 < line) from Run.clipped_marks a 0 line] at mem
      have h := (List.mem_filter.mp mem).2
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      exact atP ▸ h.2
  have extPositive (c : Nat × Nat × Nat) (mem : c ∈ front ++ back) :
      0 < c.2.1 ∧ c.2.1 ≤ line ∧ 0 < c.2.2 ∧ c.2.2 ≤ line := by
    have ⟨left, right⟩ := extent c mem
    have inFull : c ∈ columns full := by
      rw [show columns full = front ++ columns inside ++ back from fullData, List.append_assoc]
      rcases List.mem_append.mp mem with leading | trailing
      · exact List.mem_append_left _ leading
      · exact List.mem_append_right _ (List.mem_append_right _ trailing)
    obtain ⟨s, _, rfl⟩ := List.mem_map.mp inFull
    have ordered := List.all_eq_true.mp (ordered_of_check checked) s.run s.runMem
    obtain ⟨l, u⟩ := s.run.segment_endpoints_mem s.segmentMem
    have pl := (positive s.run s.runMem).trans_le (s.run.point_between_edges ordered l).1
    have pr := (positive s.run s.runMem).trans_le (s.run.point_between_edges ordered u).1
    cases dir : s.run.forward <;> simp only [Segment.traversalEndpoints, dir, Bool.false_eq_true, ↓reduceIte] at left right ⊢
    · exact ⟨pr, left, pl, right⟩
    · exact ⟨pl, left, pr, right⟩
  refine ⟨validCaps, noLonger, smaller, fewerRays, before, after, enter, leave, early, back, p, enterRay, leaveRay, read, cappedWord,
    ?_, total, ?_, pShort, ?_⟩
  · rw [← frontShape]
    exact fullData
  · rw [frontShape, List.length_append, List.length_singleton] at offset
    omega
  · rw [← frontShape]
    exact extPositive


/-- When there is an intermediate run, the capped exterior has
strictly fewer junctions. -/
theorem checked_capped_right_exterior
    {pre middle post : List Run} {a b : Run} {line bound level : Nat}
    (checked : check (pre ++ a :: (middle ++ b :: post)) = true)
    (bounded : ∀ r ∈ pre ++ a :: (middle ++ b :: post), r.right ≤ bound)
    (positive : ∀ r ∈ pre ++ a :: (middle ++ b :: post), 0 < r.left)
    (low : ∀ r ∈ pre ++ a :: (middle ++ b :: post), r.height < level)
    (aCross : a.left < line ∧ line < a.right) (bCross : b.left < line ∧ line < b.right)
    (apart : ∀ r ∈ pre ++ middle ++ post, r.right < line ∨ line < r.left)
    (separator : IsSeparator (pre ++ a :: (middle ++ b :: post)) line)
    (fresh : line ∉ stationAbscissas (pre ++ a :: (middle ++ b :: post)))
    (goRight : a.forward = true) (rise : a.height < b.height) (nontrivial : middle ≠ []) :
    let full := pre ++ a :: (middle ++ b :: post)
    let inside := slice full line bound
    let aOut := a.clipped 0 line
    let bOut := b.clipped 0 line
    let high : Run := ⟨line + 1, 0, level + 1, []⟩
    let cap : Run := ⟨0, line, level, []⟩
    let capped := pre ++ {aOut with finish := line + 1} :: high :: cap :: bOut :: post
    let columns (rs : List Run) := (Segment.all rs).map (fun s => (s.height, s.traversalEndpoints))
    check capped = true ∧ (word capped).length < (word full).length ∧
    ∃ (before after : List Junction) (enter leave : Junction)
      (early back : List (Nat × Nat × Nat)) (p : Nat),
      enter.switchWalls = true ∧ leave.switchWalls = true ∧
      word full = before ++ enter :: (word inside ++ leave :: after) ∧
      word capped = before ++ .west :: .east :: .east :: after ∧
      columns full = (early ++ [(a.height,p,line)]) ++ columns inside ++ back ∧
      columns capped = (early ++ [(a.height,p,line + 1)]) ++
        [(high.height,line + 1,0), (cap.height,0,line)] ++ back ∧
      early.length = before.length ∧ p < line ∧
      ∀ c ∈ (early ++ [(a.height,p,line)]) ++ back, 0 < c.2.1 ∧ c.2.1 ≤ line ∧ 0 < c.2.2 ∧ c.2.2 ≤ line := by
  obtain ⟨valid, _, shorter, _, data⟩ := checked_capped_right_exterior_of_ray_count checked bounded
    positive low aCross bCross apart separator fresh goRight rise
  exact ⟨valid, shorter nontrivial, data⟩

end MapFolding.RayDiagram
