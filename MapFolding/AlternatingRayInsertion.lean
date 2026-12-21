import MapFolding.RayPairInsertion

/-! Reinsert two rays into a long alternating ray block in a checked
diagram. Each covered marker needs a corresponding marker on a lower
run. When there are too few such markers, a ray in the block is exposed. -/

namespace MapFolding.RayDiagram

open RayMatching IsolatedRayPair

private theorem points_in_traversal_order {r : Run} (valid : r.wellOrdered = true) :
    r.points.Pairwise (fun a b => if r.forward then a < b else b < a) := by
  have sorted := r.pointsLeftToRight_increasing valid
  cases heading : r.forward <;> simpa [Run.pointsLeftToRight, heading, List.pairwise_reverse] using sorted

private theorem distinct_marks {r : Run} (valid : r.wellOrdered = true) : r.marks.Nodup := by
  have sorted := points_in_traversal_order valid
  have distinct : r.points.Nodup := sorted.imp (fun {_ _} rel => by
    cases heading : r.forward <;> simp only [heading, Bool.false_eq_true, ↓reduceIte] at rel <;> omega)
  have tail := (List.nodup_cons.mp distinct).2
  exact (List.nodup_append.mp tail).1.of_map Prod.fst

/-- If a collection of distinct markers is larger than the marker
inventory of the other runs, one of its markers reaches no lower run. -/
theorem exists_exposed_mark_of_count {runs before after : List Run} {r : Run}
    (checked : check runs = true) (atRun : runs = before ++ r :: after)
    {selected : List Mark} (subset : selected ⊆ r.marks) (distinct : selected.Nodup)
    (many : ((before ++ after).flatMap Run.marks).length < selected.length) :
    ∃ m ∈ selected, ∀ s ∈ runs, s.height < r.height → s.covers m.1 = false := by
  classical
  by_contra! none
  have rmem : r ∈ runs := atRun ▸ List.mem_append_right before List.mem_cons_self
  have included : selected.toFinset ⊆ ((before ++ after).flatMap Run.marks).toFinset := by
    intro m hm
    have mark : m ∈ selected := List.mem_toFinset.mp hm
    obtain ⟨s, smem, low, cover⟩ := none m mark
    have sOther : s ∈ before ++ after := by
      rw [atRun] at smem
      rcases List.mem_append.mp smem with left | right
      · exact List.mem_append_left _ left
      · rcases List.mem_cons.mp right with eq | later
        · subst s
          omega
        · exact List.mem_append_right _ later
    have hit := match_of_check checked rmem smem (subset mark) low (Bool.eq_true_of_not_eq_false cover)
    exact List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨s, sOther, hit⟩)
  have bound := (Finset.card_le_card included).trans (List.toFinset_card_le _)
  rw [List.toFinset_card_of_nodup distinct] at bound
  omega

/-- Replace an exposed marker by three alternating markers with the same
first and last label, preserving the word elsewhere and rescaling all run endpoints. -/
private theorem exists_checked_triple_of_exposed_mark_with_bounds {runs before after : List Run} {r : Run}
    (checked : check runs = true) (atRun : runs = before ++ r :: after)
    {marksBefore marksAfter : List Mark} {m : Mark} (read : r.marks = marksBefore ++ m :: marksAfter)
    (exposed : ∀ s ∈ runs, s.height < r.height → s.covers m.1 = false) :
    ∃ result : List Run, check result = true ∧
      word result = word (before ++ [{r with marks := []}]) ++
        markWord (marksBefore ++ [m, (0, m.2.reflectRows), m] ++ marksAfter) ++ nextTurn r after ++ word after ∧
      result.map (fun s => (s.start,s.finish,s.height)) =
        runs.map (fun s => (3 * s.start,3 * s.finish,s.height)) := by
  have rmem : r ∈ runs := atRun ▸ List.mem_append_right before List.mem_cons_self
  have travel := points_in_traversal_order (List.all_eq_true.mp (ordered_of_check checked) r rmem)
  let a := r.start :: marksBefore.map Prod.fst
  let b := marksAfter.map Prod.fst ++ [r.finish]
  have points : r.points = a ++ m.1 :: b := by simp [a, b, Run.points, read, List.map_append]
  obtain ⟨_, rest, cross⟩ := List.pairwise_append.mp (points ▸ travel)
  have prior (p : Nat) (hp : p ∈ a) := cross p hp m.1 (List.mem_cons_self)
  have later := (List.pairwise_cons.mp rest).1
  cases heading : r.forward
  · have lo : ∀ p ∈ r.start :: marksBefore.map Prod.fst, if r.forward then p ≤ m.1 else m.1 < p := by
      intro p hp
      simpa [heading] using prior p hp
    have hi : ∀ p ∈ (m :: marksAfter).map Prod.fst ++ [r.finish], if r.forward then m.1 < p else p ≤ m.1 := by
      intro p hp
      rcases List.mem_cons.mp hp with eq | hp
      · simp [eq, heading]
      · have bound : p < m.1 := by simpa [heading] using later p hp
        simp [heading, Nat.le_of_lt bound]
    obtain ⟨result, valid, reads, bounds⟩ :=
      exists_checked_insert_at_exposed_position_with_bounds checked atRun marksBefore (m :: marksAfter) read m.1 m.2 lo hi exposed
    refine ⟨result, valid, ?_, bounds⟩
    rw [reads]
    simp [markWord, List.map_append, List.append_assoc]
  · have split : r.marks = (marksBefore ++ [m]) ++ marksAfter := by simp [read, List.append_assoc]
    have lo : ∀ p ∈ r.start :: (marksBefore ++ [m]).map Prod.fst, if r.forward then p ≤ m.1 else m.1 < p := by
      intro p hp
      have mem : p ∈ a ++ [m.1] := by simpa [a, List.map_append] using hp
      rcases List.mem_append.mp mem with hp | eq
      · have bound : p < m.1 := by simpa [heading] using prior p hp
        simp [heading, Nat.le_of_lt bound]
      · simp [List.mem_singleton.mp eq, heading]
    have hi : ∀ p ∈ marksAfter.map Prod.fst ++ [r.finish], if r.forward then m.1 < p else p ≤ m.1 := by
      intro p hp
      simpa [heading] using later p hp
    obtain ⟨result, valid, reads, bounds⟩ := exists_checked_insert_at_exposed_position_with_bounds checked atRun
      (marksBefore ++ [m]) marksAfter split m.1 m.2.reflectRows lo hi exposed
    refine ⟨result, valid, ?_, bounds⟩
    rw [reads]
    cases color : m.2 <;> simp [markWord, color, Ray.reflectRows, List.map_append, List.append_assoc]

/-- Replace an exposed marker by three alternating markers with the same
first and last label, preserving the remaining compass letters. -/
theorem exists_checked_triple_of_exposed_mark {runs before after : List Run} {r : Run}
    (checked : check runs = true) (atRun : runs = before ++ r :: after)
    {marksBefore marksAfter : List Mark} {m : Mark} (read : r.marks = marksBefore ++ m :: marksAfter)
    (exposed : ∀ s ∈ runs, s.height < r.height → s.covers m.1 = false) :
    ∃ result : List Run, check result = true ∧
      word result = word (before ++ [{r with marks := []}]) ++
        markWord (marksBefore ++ [m, (0, m.2.reflectRows), m] ++ marksAfter) ++ nextTurn r after ++ word after := by
  obtain ⟨result,valid,reads,_⟩ := exists_checked_triple_of_exposed_mark_with_bounds checked atRun read exposed
  exact ⟨result,valid,reads⟩

private structure MarkerFactor (runs : List Run) (leading core trailing : List Junction) where
  before : List Run
  run : Run
  after : List Run
  marksBefore : List Mark
  marks : List Mark
  marksAfter : List Mark
  atRun : runs = before ++ run :: after
  split : run.marks = marksBefore ++ marks ++ marksAfter
  leading_eq : leading = word (before ++ [{run with marks := []}]) ++ markWord marksBefore
  core_eq : core = markWord marks
  trailing_eq : trailing = markWord marksAfter ++ nextTurn run after ++ word after

private theorem split_marks {ms : List Mark} {a b c : List Junction} (reads : markWord ms = a ++ b ++ c) :
    ∃ left mid right : List Mark, ms = left ++ mid ++ right ∧
      a = markWord left ∧ b = markWord mid ∧ c = markWord right := by
  unfold markWord at reads
  obtain ⟨ab, right, hms, hab, hc⟩ := List.map_eq_append_iff.mp reads
  obtain ⟨left, mid, h', ha, hb⟩ := List.map_eq_append_iff.mp hab
  exact ⟨left, mid, right, hms.trans (by rw [h']), ha.symm, hb.symm, hc.symm⟩

private theorem MarkerFactor.at_head {r : Run} {after : List Run} {leading core rest trailing : List Junction}
    (reads : markWord r.marks = leading ++ core ++ rest)
    (tail : trailing = rest ++ nextTurn r after ++ word after) :
    Nonempty (MarkerFactor (r :: after) leading core trailing) := by
  obtain ⟨left, mid, right, ms, l, c, t⟩ := split_marks reads
  exact ⟨⟨[], r, after, left, mid, right, rfl, ms, l, c, tail.trans (by rw [t])⟩⟩

private theorem marker_factor {runs : List Run} {leading core trailing : List Junction}
    (reads : word runs = leading ++ core ++ trailing) (nonempty : core ≠ [])
    (rays : ∀ j ∈ core, j.switchWalls = true) :
    Nonempty (MarkerFactor runs leading core trailing) := by
  induction runs generalizing leading with
  | nil =>
    simp only [word, List.append_eq_nil_iff, eq_comm] at reads
    exact (nonempty reads.1.2).elim
  | cons r rs ih =>
    cases rs with
    | nil =>
      exact MarkerFactor.at_head (after := []) (by simpa [word, markWord] using reads) (by simp [nextTurn, word])
    | cons next following =>
      let turn : Junction := if next.height < r.height then .east else .west
      let remaining := word (next :: following)
      have notRay : turn.switchWalls = false := by
        simp only [turn]
        split <;> rfl
      rw [show word (r :: next :: following) = markWord r.marks ++ [turn] ++ remaining from rfl,
        List.append_assoc, List.singleton_append, List.append_assoc] at reads
      rcases List.append_eq_append_iff.mp reads with ⟨extra, lead, body⟩ | ⟨rest, marks, body⟩
      · cases extra with
        | nil =>
          cases core with
          | nil => exact (nonempty rfl).elim
          | cons first rest =>
            have eq : turn = first := (List.cons.inj body).1
            rw [eq] at notRay
            exact (Bool.false_ne_true (notRay.symm.trans (rays first List.mem_cons_self))).elim
        | cons t extra =>
          have ⟨tag, readsRest⟩ := List.cons.inj body
          have restWord : word (next :: following) = extra ++ core ++ trailing := by
            calc
              _ = extra ++ (core ++ trailing) := readsRest
              _ = _ := (List.append_assoc ..).symm
          obtain ⟨found⟩ := ih restWord
          have connector : nextTurn r (found.before ++ [{found.run with marks := []}]) = [turn] := by
            have head := congrArg List.head? found.atRun
            cases h : found.before with
            | nil =>
              have same : next = found.run := by simpa [h] using head
              simp [nextTurn, turn, same]
            | cons p ps =>
              have same : next = p := by simpa [h] using head
              simp [nextTurn, turn, same]
          refine ⟨⟨r :: found.before, found.run, found.after, found.marksBefore, found.marks,
            found.marksAfter, congrArg (r :: ·) found.atRun, found.split, ?_, found.core_eq, found.trailing_eq⟩⟩
          rw [lead, ← tag]
          change markWord r.marks ++ turn :: extra =
            markWord r.marks ++ nextTurn r (found.before ++ [{found.run with marks := []}]) ++
              word (found.before ++ [{found.run with marks := []}]) ++ markWord found.marksBefore
          rw [connector]
          simpa only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] using
            congrArg (fun suffix => markWord r.marks ++ turn :: suffix) found.leading_eq
      · rcases List.append_eq_append_iff.mp body.symm with ⟨extra, coreEq, tail⟩ | ⟨post, restEq, tail⟩
        · cases extra with
          | nil =>
            exact MarkerFactor.at_head (after := next :: following) (rest := [])
              (by simpa [coreEq] using marks) (by simpa [nextTurn, turn, remaining] using tail.symm)
          | cons t ts =>
            have tag := (List.cons.inj tail).1
            have mem : turn ∈ core := by simp [coreEq, tag]
            exact (Bool.false_ne_true (notRay.symm.trans (rays turn mem))).elim
        · exact MarkerFactor.at_head (after := next :: following) (rest := post)
            (marks.trans (by rw [restEq, List.append_assoc]))
            (by simpa [nextTurn, turn, remaining, List.append_assoc] using tail)

private theorem word_length (rs : List Run) :
    (word rs).length = (rs.flatMap Run.marks).length + (rs.length - 1) := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    rw [show word (r :: rs) = markWord r.marks ++ nextTurn r rs ++ word rs from rfl]
    simp only [List.length_append, ih]
    cases rs <;> simp [markWord, nextTurn, Nat.add_assoc] <;> omega

private theorem marks_length_le_word_length (rs : List Run) :
    (rs.flatMap Run.marks).length ≤ (word rs).length := by rw [word_length]; omega

private theorem MarkerFactor.outside_count {runs : List Run} {leading core trailing : List Junction}
    (factor : MarkerFactor runs leading core trailing) :
    ((factor.before ++ factor.after).flatMap Run.marks).length ≤ leading.length + trailing.length := by
  have left := marks_length_le_word_length (factor.before ++ [{factor.run with marks := []}])
  have right := marks_length_le_word_length factor.after
  simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil] at left ⊢
  have leadLen := congrArg List.length factor.leading_eq
  have tailLen := congrArg List.length factor.trailing_eq
  simp only [List.length_append] at leadLen tailLen ⊢
  omega

private def letter (ray : Ray) : Junction := if ray = .north then .north else .south

/-- The compass letters of a consecutive alternating ray block. -/
def alternatingRayWord (ray : Ray) : Nat → List Junction
  | 0 => []
  | n + 1 => letter ray :: alternatingRayWord ray.reflectRows n

@[simp] theorem alternatingRayWord_length (ray : Ray) (n : Nat) :
    (alternatingRayWord ray n).length = n := by
  induction n generalizing ray with
  | zero => rfl
  | succ n ih => simp [alternatingRayWord, ih]

private theorem alternatingRayWord_rays {ray : Ray} {n : Nat} {j : Junction}
    (mem : j ∈ alternatingRayWord ray n) : j.switchWalls = true := by
  induction n generalizing ray with
  | zero => simp [alternatingRayWord] at mem
  | succ n ih =>
    rcases List.mem_cons.mp mem with rfl | tail
    · cases ray <;> rfl
    · exact ih tail

private theorem letter_injective : Function.Injective letter := by
  intro a b same
  cases a <;> cases b <;> simp_all [letter]

private theorem alternatingRayWord_triple (ray color : Ray) (n : Nat) (a b : List Junction)
    (reads : alternatingRayWord ray n = a ++ letter color :: b) :
    alternatingRayWord ray (n + 2) =
      a ++ letter color :: letter color.reflectRows :: letter color :: b := by
  induction a generalizing n ray with
  | nil =>
    cases n with
    | zero => simp [alternatingRayWord] at reads
    | succ n =>
      obtain ⟨colorEq, tail⟩ := List.cons.inj reads
      have same := letter_injective colorEq
      subst color
      cases ray <;> simp [alternatingRayWord, Ray.reflectRows, ← tail]
  | cons j a ih =>
    cases n with
    | zero => simp [alternatingRayWord] at reads
    | succ n =>
      obtain ⟨rfl, tail⟩ := List.cons.inj reads
      change letter ray :: alternatingRayWord ray.reflectRows (n + 2) =
        letter ray :: (a ++ letter color :: letter color.reflectRows :: letter color :: b)
      rw [ih _ _ tail]

/-- Extend a consecutive alternating ray block by two letters in a
checked diagram. Counting the letters outside the block bounds the
number of lower markers that can obstruct insertion. Heights stay
fixed and all run endpoints are multiplied by three. -/
theorem exists_checked_extend_alternating_rays_with_bounds {runs : List Run} (checked : check runs = true)
    (leading trailing : List Junction) (ray : Ray) (n : Nat)
    (reads : word runs = leading ++ alternatingRayWord ray n ++ trailing)
    (many : leading.length + trailing.length < n) :
    ∃ result : List Run, check result = true ∧
      word result = leading ++ alternatingRayWord ray (n + 2) ++ trailing ∧
      result.map (fun s => (s.start,s.finish,s.height)) =
        runs.map (fun s => (3 * s.start,3 * s.finish,s.height)) := by
  have nonempty : alternatingRayWord ray n ≠ [] := by
    intro empty
    have length := alternatingRayWord_length ray n
    rw [empty, List.length_nil] at length
    omega
  obtain ⟨factor⟩ := marker_factor reads nonempty (fun _ => alternatingRayWord_rays)
  have rmem : factor.run ∈ runs :=
    Eq.mpr (congrArg (fun rs => factor.run ∈ rs) factor.atRun) (List.mem_append_right _ List.mem_cons_self)
  have ordered := List.all_eq_true.mp (ordered_of_check checked) factor.run rmem
  have sub : List.Sublist factor.marks factor.run.marks := by
    rw [factor.split, List.append_assoc]
    exact (List.sublist_append_left _ _).trans (List.sublist_append_right _ _)
  have length : factor.marks.length = n := by
    have eq := congrArg List.length factor.core_eq
    simpa [markWord] using eq.symm
  have count := factor.outside_count
  obtain ⟨m, mem, exposed⟩ := exists_exposed_mark_of_count checked factor.atRun sub.subset
    ((distinct_marks ordered).sublist sub) (by omega)
  obtain ⟨a, b, split⟩ := List.append_of_mem mem
  have splitRun : factor.run.marks =
      (factor.marksBefore ++ a) ++ m :: (b ++ factor.marksAfter) := by
    rw [factor.split, split]
    simp [List.append_assoc]
  obtain ⟨result, valid, inserted, bounds⟩ := exists_checked_triple_of_exposed_mark_with_bounds checked factor.atRun splitRun exposed
  have core : alternatingRayWord ray n = markWord a ++ letter m.2 :: markWord b := by
    rw [factor.core_eq, split]
    simp [markWord, letter]
  have enlarged := alternatingRayWord_triple ray m.2 n (markWord a) (markWord b) core
  refine ⟨result, valid, ?_, bounds⟩
  calc
    word result = _ := inserted
    _ = (word (factor.before ++ [{factor.run with marks := []}]) ++ markWord factor.marksBefore) ++
        alternatingRayWord ray (n + 2) ++
        (markWord factor.marksAfter ++ nextTurn factor.run factor.after ++ word factor.after) := by
      rw [enlarged]
      simp [markWord, letter, List.append_assoc]
    _ = _ := congrArg₂ (fun left right => left ++ alternatingRayWord ray (n + 2) ++ right)
      factor.leading_eq.symm factor.trailing_eq.symm

/-- Extend a consecutive alternating ray block by two letters in a
checked diagram. Counting the letters outside the block bounds the
number of lower markers that can obstruct insertion. -/
theorem exists_checked_extend_alternating_rays {runs : List Run} (checked : check runs = true)
    (leading trailing : List Junction) (ray : Ray) (n : Nat)
    (reads : word runs = leading ++ alternatingRayWord ray n ++ trailing)
    (many : leading.length + trailing.length < n) :
    ∃ result : List Run, check result = true ∧
      word result = leading ++ alternatingRayWord ray (n + 2) ++ trailing := by
  obtain ⟨result,valid,wordRead,_⟩ :=
    exists_checked_extend_alternating_rays_with_bounds checked leading trailing ray n reads many
  exact ⟨result,valid,wordRead⟩

/-- The alternating ray insertion preserves a strict extreme finish,
since it rescales every run endpoint by the same positive factor. -/
theorem exists_check_extend_alternating_rays_of_extreme_finish {past : List Run} {last : Run}
    (checked : check (past ++ [last]) = true)
    (extreme : ∀ s ∈ past, if last.forward then s.right < last.finish else last.finish < s.left)
    (leading trailing : List Junction) (ray : Ray) (n : Nat)
    (reads : word (past ++ [last]) = leading ++ alternatingRayWord ray n ++ trailing)
    (many : leading.length + trailing.length < n) :
    ∃ before ending, check (before ++ [ending]) = true ∧
      word (before ++ [ending]) = leading ++ alternatingRayWord ray (n+2) ++ trailing ∧
      ∀ s ∈ before, if ending.forward then s.right < ending.finish else ending.finish < s.left := by
  obtain ⟨result,valid,expanded,bounds⟩ :=
    exists_checked_extend_alternating_rays_with_bounds checked leading trailing ray n reads many
  have nonempty : result ≠ [] := fun eq => by
    have count := congrArg List.length bounds
    simp [eq] at count
  obtain ⟨before,ending,rfl⟩ : ∃ before ending, result = before ++ [ending] :=
    ⟨result.dropLast,result.getLast nonempty,(List.dropLast_append_getLast nonempty).symm⟩
  simp only [List.map_append,List.map_singleton] at bounds
  obtain ⟨prefixBounds,endpoints⟩ := List.append_inj' bounds (by simp)
  have lastEq : ending.start = 3 * last.start ∧ ending.finish = 3 * last.finish ∧ ending.height = last.height := by
    simpa only [List.singleton_inj,Prod.mk.injEq] using endpoints
  have direction : ending.forward = last.forward := by
    apply Bool.eq_iff_iff.mpr
    change decide (ending.start < ending.finish) = true ↔ decide (last.start < last.finish) = true
    simp only [lastEq.1,lastEq.2.1,decide_eq_true_eq]
    omega
  refine ⟨before,ending,valid,expanded,fun s mem => ?_⟩
  have mapped := List.mem_map_of_mem (f := fun s => (s.start,s.finish,s.height)) mem
  rw [prefixBounds] at mapped
  obtain ⟨r,old,same⟩ := List.mem_map.mp mapped
  have oldEq : s.start = 3 * r.start ∧ s.finish = 3 * r.finish ∧ s.height = r.height := by
    simpa only [Prod.mk.injEq] using same.symm
  have outside := extreme r old
  rw [direction,lastEq.2.1]
  cases heading : last.forward <;>
    simp only [heading,Bool.false_eq_true,ite_false,ite_true,Run.left,Run.right,oldEq.1,oldEq.2.1] at outside ⊢ <;> omega

/-- Solver acceptance lifts from a shorter alternating block when the
block is longer than the combined leading and trailing words. -/
theorem solveWordCached_extend_alternating_rays (leading trailing : List Junction) (ray : Ray) (n : Nat)
    (many : leading.length + trailing.length < n)
    (accepted : GluingCandidate.solveWordCached (leading ++ alternatingRayWord ray n ++ trailing) = true) :
    GluingCandidate.solveWordCached (leading ++ alternatingRayWord ray (n + 2) ++ trailing) = true := by
  obtain ⟨rs, reads, checked⟩ := (GluingCandidate.AcceptedGap.solveWordCached_iff_diagram _).mp accepted
  obtain ⟨result, valid, expanded⟩ := exists_checked_extend_alternating_rays checked leading trailing ray n reads many
  exact (GluingCandidate.AcceptedGap.solveWordCached_iff_diagram _).mpr ⟨result, expanded, valid⟩

private theorem points_length (rs : List Run) :
    (rs.flatMap Run.points).length = (rs.flatMap Run.marks).length + 2 * rs.length := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [List.flatMap_cons, List.length_append, List.length_cons,
      Run.points, List.length_map, List.length_nil, ih]; omega

private theorem MarkerFactor.outside_points {runs : List Run} {leading core trailing : List Junction}
    (factor : MarkerFactor runs leading core trailing) :
    ((factor.before ++ factor.after).flatMap Run.points).length ≤ 2 * (leading.length + trailing.length) := by
  have leadLen := congrArg List.length factor.leading_eq
  have tailLen := congrArg List.length factor.trailing_eq
  have turnLength : (nextTurn factor.run factor.after).length + (factor.after.length - 1) =
      factor.after.length := by cases factor.after <;> simp [nextTurn, Nat.add_comm]
  simp only [List.length_append, word_length, List.length_singleton, List.flatMap_append, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, Nat.add_sub_cancel] at leadLen tailLen
  simp only [points_length, List.flatMap_append, List.length_append]
  omega

private def pairFirst (ms : List Mark) (i : Fin (ms.length / 2)) : Mark :=
  ms[2 * i.val]'(by have := i.isLt; omega)

private def pairSecond (ms : List Mark) (i : Fin (ms.length / 2)) : Mark :=
  ms[2 * i.val + 1]'(by have := i.isLt; omega)

private theorem separated_pair_windows {ms : List Mark} {forward : Bool}
    (order : ms.Pairwise (fun a b => if forward then a.1 < b.1 else b.1 < a.1))
    {i j : Fin (ms.length / 2)} (lt : i.val < j.val) :
    max (pairFirst ms i).1 (pairSecond ms i).1 < min (pairFirst ms j).1 (pairSecond ms j).1 ∨
      max (pairFirst ms j).1 (pairSecond ms j).1 < min (pairFirst ms i).1 (pairSecond ms i).1 := by
  have compare {a b : Nat} (ha : a < ms.length) (hb : b < ms.length) (h : a < b) :
      if forward then (ms[a]'ha).1 < (ms[b]'hb).1 else (ms[b]'hb).1 < (ms[a]'ha).1 :=
    order.rel_getElem_of_lt ha hb h
  have ib := i.isLt
  have jb := j.isLt
  have upI := compare (a := 2 * i.val) (b := 2 * i.val + 1) (by omega) (by omega) (by omega)
  have upJ := compare (a := 2 * j.val) (b := 2 * j.val + 1) (by omega) (by omega) (by omega)
  have gap := compare (a := 2 * i.val + 1) (b := 2 * j.val) (by omega) (by omega) (by omega)
  cases forward <;> simp only [Bool.false_eq_true, ↓reduceIte] at upI upJ gap <;>
    unfold pairFirst pairSecond <;> omega

private theorem exists_clear_pair {ms : List Mark} {forward : Bool} (outside : List Run)
    (order : ms.Pairwise (fun a b => if forward then a.1 < b.1 else b.1 < a.1))
    (many : (outside.flatMap Run.points).length < ms.length / 2) :
    ∃ (left right : List Mark) (a b : Mark), ms = left ++ a :: b :: right ∧
      ∀ s ∈ outside, ∀ p ∈ s.points, p < min a.1 b.1 ∨ max a.1 b.1 < p := by
  have site : ∃ i : Fin (ms.length / 2), ∀ s ∈ outside, ∀ p ∈ s.points,
      p < min (pairFirst ms i).1 (pairSecond ms i).1 ∨ max (pairFirst ms i).1 (pairSecond ms i).1 < p := by
    classical
    by_contra! blocked
    choose s inList x inRun left right using blocked
    let pick (i : Fin (ms.length / 2)) : (outside.flatMap Run.points).toFinset :=
      ⟨x i, List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨s i, inList i, inRun i⟩)⟩
    have inj : Function.Injective pick := by
      intro i j eq
      have same : x i = x j := congrArg Subtype.val eq
      by_contra different
      have li := left i
      have ri := right i
      have lj := left j
      have rj := right j
      rcases lt_or_gt_of_ne (mt Fin.ext different : i.val ≠ j.val) with ij | ji
      · have sep := separated_pair_windows order ij
        omega
      · have sep := separated_pair_windows order ji
        omega
    have count := Fintype.card_le_of_injective pick inj
    simp only [Fintype.card_fin, Fintype.card_coe] at count
    exact (Nat.not_lt_of_ge (count.trans (List.toFinset_card_le _))) many
  obtain ⟨i, clear⟩ := site
  have ib := i.isLt
  refine ⟨ms.take (2 * i.val), ms.drop (2 * i.val + 2), pairFirst ms i, pairSecond ms i, ?_, clear⟩
  calc
    ms = ms.take (2 * i.val) ++ ms.drop (2 * i.val) := (List.take_append_drop ..).symm
    _ = _ := by
      rw [List.drop_eq_getElem_cons (by omega : 2 * i.val < ms.length),
        List.drop_eq_getElem_cons (by omega : 2 * i.val + 1 < ms.length)]
      rfl

private theorem alternatingRayWord_delete_pair (ray a b : Ray) (n : Nat) (left right : List Junction)
    (reads : alternatingRayWord ray (n + 2) = left ++ letter a :: letter b :: right) :
    b = a.reflectRows ∧ alternatingRayWord ray n = left ++ right := by
  induction left generalizing n ray with
  | nil =>
    have parts := List.cons.inj reads
    obtain ⟨second, tail⟩ := List.cons.inj parts.2
    have first := letter_injective parts.1
    exact ⟨(letter_injective second).symm.trans (congrArg Ray.reflectRows first),
      by simpa only [Ray.reflectRows_reflectRows, List.nil_append] using tail⟩
  | cons j left ih =>
    cases n with
    | zero =>
      have len := congrArg List.length reads
      simp only [alternatingRayWord_length, List.length_append, List.length_cons] at len
      omega
    | succ n =>
      obtain ⟨rfl, tail⟩ := List.cons.inj reads
      obtain ⟨opposite, trimmed⟩ := ih ray.reflectRows n tail
      exact ⟨opposite, congrArg (letter ray :: ·) trimmed⟩

/-- If the alternating block has more disjoint marker pairs than there
are points on other runs, one pair can be deleted from a checked diagram.
Twice the length of the word outside the factor bounds that point count. -/
theorem exists_checked_shorten_alternating_rays {runs : List Run} (checked : check runs = true)
    (leading trailing : List Junction) (ray : Ray) (n : Nat)
    (reads : word runs = leading ++ alternatingRayWord ray (n + 2) ++ trailing)
    (many : 2 * (leading.length + trailing.length) < (n + 2) / 2) :
    ∃ result : List Run, check result = true ∧ word result = leading ++ alternatingRayWord ray n ++ trailing := by
  have nonempty : alternatingRayWord ray (n + 2) ≠ [] := by
    intro empty
    have length := congrArg List.length empty
    simp at length
  obtain ⟨factor⟩ := marker_factor reads nonempty (fun _ => alternatingRayWord_rays)
  have rmem : factor.run ∈ runs :=
    Eq.mpr (congrArg (fun rs => factor.run ∈ rs) factor.atRun) (List.mem_append_right _ List.mem_cons_self)
  have order := factor.run.marks_in_traversal_order (List.all_eq_true.mp (ordered_of_check checked) factor.run rmem)
  have sub : List.Sublist factor.marks factor.run.marks := by
    rw [factor.split, List.append_assoc]
    exact (List.sublist_append_left _ _).trans (List.sublist_append_right _ _)
  have length : factor.marks.length = n + 2 := by
    simpa [markWord] using (congrArg List.length factor.core_eq).symm
  obtain ⟨left, right, a, b, split, clear⟩ := exists_clear_pair (factor.before ++ factor.after)
    (order.sublist sub) (by rw [length]; exact lt_of_le_of_lt factor.outside_points many)
  have core : alternatingRayWord ray (n + 2) = markWord left ++ letter a.2 :: letter b.2 :: markWord right := by
    rw [factor.core_eq, split]
    simp [markWord, letter]
  obtain ⟨opposite, trimmed⟩ := alternatingRayWord_delete_pair ray a.2 b.2 n (markWord left) (markWord right) core
  have splitRun : factor.run.marks =
      (factor.marksBefore ++ left) ++ a :: b :: (right ++ factor.marksAfter) := by
    rw [factor.split, split]
    simp [List.append_assoc]
  have valid := check_delete_isolated_pair checked factor.atRun splitRun opposite clear
  let shorter := {factor.run with marks := (factor.marksBefore ++ left) ++ (right ++ factor.marksAfter)}
  refine ⟨factor.before ++ shorter :: factor.after, valid, ?_⟩
  calc
    word (factor.before ++ shorter :: factor.after) =
        (word (factor.before ++ [{factor.run with marks := []}]) ++ markWord factor.marksBefore) ++
          alternatingRayWord ray n ++
          (markWord factor.marksAfter ++ nextTurn factor.run factor.after ++ word factor.after) := by
      rw [word_through_run, trimmed]
      simp [shorter, markWord, nextTurn, List.append_assoc]
    _ = _ := congrArg₂ (fun a b => a ++ alternatingRayWord ray n ++ b)
      factor.leading_eq.symm factor.trailing_eq.symm

/-- Under the long-run bound, accepting the alternating factor is
equivalent to accepting its contraction by two letters. -/
theorem solveWordCached_alternating_rays_iff (leading trailing : List Junction) (ray : Ray) (n : Nat)
    (many : 2 * (leading.length + trailing.length) < (n + 1) / 2) :
    GluingCandidate.solveWordCached (leading ++ alternatingRayWord ray (n + 2) ++ trailing) = true ↔
      GluingCandidate.solveWordCached (leading ++ alternatingRayWord ray n ++ trailing) = true := by
  constructor
  · intro accepted
    obtain ⟨rs, reads, checked⟩ := (GluingCandidate.AcceptedGap.solveWordCached_iff_diagram _).mp accepted
    obtain ⟨result, valid, shorter⟩ := exists_checked_shorten_alternating_rays checked leading trailing ray n
      reads (by omega)
    exact (GluingCandidate.AcceptedGap.solveWordCached_iff_diagram _).mpr ⟨result, shorter, valid⟩
  · exact solveWordCached_extend_alternating_rays leading trailing ray n (by omega)

end MapFolding.RayDiagram
