import MapFolding.CorrectnessReduction

/-! Reflect a suffix of the final run into the next free layer. The
result supplies a shorter-word reduction for terminal folds whose rays
repeat in reverse order. -/

namespace MapFolding.RayDiagram

open RayMatching

private theorem zip_tail_push {α : Type*} (xs : List α) (x : α) :
    (xs ++ [x]).zip (xs ++ [x]).tail =
      xs.zip xs.tail ++ xs.getLast?.toList.map (fun s => (s, x)) := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
    cases rest with
    | nil => rfl
    | cons b rest =>
      simpa [List.getLast?_cons_cons] using congrArg (List.cons (a, b)) ih

private theorem conditions_snoc_reflected_run {past : List Run} {last added : Run}
    (oldPath : RunConnections (past ++ [last])) (oldConds : RunConditions (past ++ [last]))
    (distinct : added.height ≠ last.height)
    (levels : ∀ s ∈ past, s.height < min last.height added.height ∨ max last.height added.height < s.height)
    (start : added.start = last.finish) (direction : added.forward = !last.forward)
    (inside : last.left ≤ added.left ∧ added.right ≤ last.right)
    (avoidsStart : added.covers last.start = false)
    (station : added.finish ∉ stationAbscissas (past ++ [last]))
    (clear : ∀ s ∈ past ++ [last], ∀ m ∈ s.marks, m.1 ≠ added.finish)
    (ordered : added.wellOrdered = true)
    (copies : ∀ m ∈ added.marks, m ∈ last.marks)
    (required : ∀ s ∈ past ++ [last], added.height < s.height → ∀ m ∈ last.marks,
      s.covers m.1 = true → added.covers m.1 = true → m ∈ added.marks) :
    RunConnections (past ++ [last] ++ [added]) ∧
      (balancedSegments (past ++ [last] ++ [added]) = true → RunConditions (past ++ [last] ++ [added])) := by
  let old := past ++ [last]
  have oldLast : last ∈ old := by simp [old]
  have covers {x : Nat} (hit : added.covers x = true) : last.covers x = true := by
    obtain ⟨lo, hi⟩ := (by simpa [Run.covers] using hit : added.left ≤ x ∧ x ≤ added.right)
    simp [Run.covers, inside.1.trans lo, hi.trans inside.2]
  have side {s : Run} (mem : s ∈ old) (ne : s ≠ last) :
      s.height < min last.height added.height ∨ max last.height added.height < s.height := by
    rcases List.mem_append.mp mem with hp | hl
    · exact levels s hp
    · exact (ne (List.mem_singleton.mp hl)).elim
  have below (s : Run) (mem : s ∈ old) (ne : s ≠ last) :
      s.height < added.height ↔ s.height < last.height := by
    have relation := side mem ne
    omega
  have above (s : Run) (mem : s ∈ old) (ne : s ≠ last) :
      added.height < s.height ↔ last.height < s.height := by
    have relation := side mem ne
    omega
  have oldOrder : old.all Run.wellOrdered = true := oldConds.ordered
  have stations : stationAbscissas (old ++ [added]) = stationAbscissas old ++ [added.finish] := by
    cases past <;> simp [old, stationAbscissas, List.append_assoc]
  have oldJoin (a b : Run) (mem : (a,b) ∈ old.zip old.tail) :
      joins (old ++ [added]) a b = true := by
    have actual := oldPath.connectors a b mem
    have am := (List.of_mem_zip mem).1
    have bm := List.mem_of_mem_tail (List.of_mem_zip mem).2
    have addClear : Bool.not (decide (min a.height b.height < added.height ∧
        added.height < max a.height b.height) && added.covers a.finish) = true := by
      rw [Bool.not_eq_true']
      apply Bool.eq_false_iff.mpr
      intro hit
      obtain ⟨heights, contains⟩ := Bool.and_eq_true_iff.mp hit
      have bounds := of_decide_eq_true heights
      by_cases atB : b = last
      · have eq : a.finish = last.start := atB ▸ (beq_iff_eq.mp (Bool.and_eq_true_iff.mp
          (Bool.and_eq_true_iff.mp actual).1).1)
        rw [eq, avoidsStart] at contains
        cases contains
      · have atA : a ≠ last := by
          intro eq
          subst a
          have drop : (last,b) ∈ past.zip past.tail ∨
              (last,b) ∈ past.getLast?.toList.map (fun s => (s,last)) := by
            simpa only [old, zip_tail_push, List.mem_append] using mem
          rcases drop with early | edge
          · have same := (List.of_mem_zip early).1
            have dup := List.nodup_append.mp (by
              simpa [old] using oldConds.heights :
                ((past.map Run.height) ++ [last.height]).Nodup)
            exact dup.2.2 _ (List.mem_map_of_mem same) _ (by simp) rfl
          · obtain ⟨r, _, pair⟩ := List.mem_map.mp edge
            exact atB (congrArg Prod.snd pair).symm
        have lowA := below a am atA
        have lowB := below b bm atB
        have highA := above a am atA
        have highB := above b bm atB
        have between : min a.height b.height < last.height ∧ last.height < max a.height b.height := by
          simp only [min_lt_iff, lt_max_iff] at bounds ⊢
          exact ⟨bounds.1.imp lowA.mp lowB.mp, bounds.2.imp highA.mp highB.mp⟩
        have checkLast := List.all_eq_true.mp
          (Bool.and_eq_true_iff.mp actual).2 last oldLast
        simp [between, covers contains] at checkLast
    change joins old a b = true at actual
    simpa only [joins, List.all_append, List.all_cons, List.all_nil, addClear, Bool.and_true] using actual
  have path : RunConnections (old ++ [added]) := by
    refine ⟨?_, ?_, ?_⟩
    · rw [stations, List.nodup_append]
      exact ⟨oldPath.stations, by simp, fun x xm y ym eq =>
        station ((eq.trans (List.mem_singleton.mp ym)) ▸ xm)⟩
    · intro a b mem
      rw [zip_tail_push] at mem
      rcases List.mem_append.mp mem with kept | new
      · exact oldJoin a b kept
      · have eq : (a,b) = (last, added) := by simpa [old] using new
        cases eq
        have turns : (last.forward != added.forward) = true := by rw [direction]; cases last.forward <;> rfl
        simp only [joins, start, beq_self_eq_true, turns, Bool.true_and]
        apply List.all_eq_true.mpr
        intro s sm
        by_cases between : min last.height added.height < s.height ∧
            s.height < max last.height added.height
        · exfalso
          rcases List.mem_append.mp sm with oldS | fresh
          · by_cases ne : s ≠ last
            · have rel := side oldS ne
              omega
            · have eq : s = last := not_not.mp ne
              subst s
              omega
          · have eq : s = added := List.mem_singleton.mp fresh
            subst s
            omega
        · simp only [between, decide_false, Bool.false_and, Bool.not_false]
    · intro s sm m hm
      rw [stations, List.mem_append, List.mem_singleton]
      rcases List.mem_append.mp sm with oldS | fresh
      · exact not_or.mpr ⟨oldPath.marks s oldS m hm, clear s oldS m hm⟩
      · obtain rfl := List.mem_singleton.mp fresh
        have used := copies m hm
        exact not_or.mpr ⟨oldPath.marks last oldLast m used, clear last oldLast m used⟩
  have oldMatch := oldConds.matched
  have matched : matchingRays (old ++ [added]) = true := by
    apply List.all_eq_true.mpr
    intro s sm
    apply List.all_eq_true.mpr
    intro m hm
    apply List.all_eq_true.mpr
    intro t tm
    by_cases reached : t.height < s.height ∧ t.covers m.1 = true
    · have marker : m ∈ t.marks := by
        rcases List.mem_append.mp sm with oldS | freshS <;> rcases List.mem_append.mp tm with oldT | freshT
        · exact match_of_matchingRays oldMatch oldS oldT hm reached.1 reached.2
        · obtain rfl := List.mem_singleton.mp freshT
          have lastMark : m ∈ last.marks := by
            by_cases eq : s = last
            · exact eq ▸ hm
            · exact match_of_matchingRays oldMatch oldS oldLast hm
                ((above s oldS eq).mp reached.1) (covers reached.2)
          have bounds := s.mark_inside (List.all_eq_true.mp oldOrder s oldS) hm
          exact required s oldS reached.1 m lastMark
            (by simp [Run.covers, bounds.1.le, bounds.2.le]) reached.2
        · obtain rfl := List.mem_singleton.mp freshS
          by_cases eq : t = last
          · exact eq.symm ▸ copies m hm
          · exact match_of_matchingRays oldMatch oldLast oldT (copies m hm)
              ((below t oldT eq).mp reached.1) reached.2
        · obtain rfl := List.mem_singleton.mp freshS
          obtain rfl := List.mem_singleton.mp freshT
          exact ((lt_irrefl _) reached.1).elim
      simp [reached.1, reached.2, marker]
    · by_cases level : t.height < s.height
      · have noCover : t.covers m.1 = false := Bool.eq_false_iff.mpr (fun yes => reached ⟨level,yes⟩)
        simp [noCover]
      · simp [level]
  have marksOrdered : (old ++ [added]).all Run.wellOrdered = true := by
    simp [oldOrder, ordered]
  have freshHeight : added.height ∉ old.map Run.height := by
    intro mem
    obtain ⟨r, hr, eq⟩ := List.mem_map.mp mem
    by_cases ne : r ≠ last
    · have rel := side hr ne
      omega
    · exact distinct (eq.symm.trans (congrArg Run.height (by simpa using ne : r = last)))
  have heightOrder : ((old ++ [added]).map Run.height).Nodup := by
    rw [List.map_append, List.map_singleton, List.nodup_append]
    exact ⟨oldConds.heights, by simp, fun a am b bm eq =>
      freshHeight ((eq.trans (List.mem_singleton.mp bm)) ▸ am)⟩
  exact ⟨path, fun balance => ⟨marksOrdered, heightOrder, matched, balance⟩⟩

/-- Insert a copy of the final run's first few gaps in the reverse
direction, in a layer immediately below the final run. The new end
gap and the part of the last old gap that it overlaps carry no old
interior marks. -/
private theorem connections_snoc_reflected_lower_run {past : List Run} {last added : Run}
    (oldPath : RunConnections (past ++ [last])) (oldConds : RunConditions (past ++ [last]))
    (lower : added.height < last.height)
    (levels : ∀ s ∈ past, s.height < added.height ∨ last.height < s.height)
    (start : added.start = last.finish) (direction : added.forward = !last.forward)
    (inside : last.left ≤ added.left ∧ added.right ≤ last.right)
    (avoidsStart : added.covers last.start = false)
    (station : added.finish ∉ stationAbscissas (past ++ [last]))
    (clear : ∀ s ∈ past ++ [last], ∀ m ∈ s.marks, m.1 ≠ added.finish)
    (ordered : added.wellOrdered = true)
    (copies : ∀ m, m ∈ added.marks ↔ m ∈ last.marks ∧ added.covers m.1 = true)
    (newGaps : ∀ a b, (a, b) ∈ added.segments →
      (a, b) ∈ last.segments ∨ ∀ s ∈ past ++ [last], ∀ m ∈ s.marks, ¬ (a < m.1 ∧ m.1 < b))
    (oldGaps : ∀ a b, (a, b) ∈ last.segments →
      (∀ s ∈ past ++ [last], ∀ m ∈ s.marks, a < m.1 → m.1 < b → added.covers m.1 = true) ∨
      ((∀ s ∈ past ++ [last], ∀ m ∈ s.marks, a < m.1 → m.1 < b → added.covers m.1 = false) ∧
        (constrained ((past ++ [last]) ++ [added]) last a b = true →
          constrained (past ++ [last]) last a b = true))) :
    RunConnections (past ++ [last] ++ [added]) ∧ RunConditions (past ++ [last] ++ [added]) := by
  let old := past ++ [last]
  have oldLast : last ∈ old := by simp [old]
  have covers {x : Nat} (hit : added.covers x = true) : last.covers x = true := by
    obtain ⟨lo, hi⟩ := (by simpa [Run.covers] using hit : added.left ≤ x ∧ x ≤ added.right)
    simp [Run.covers, inside.1.trans lo, hi.trans inside.2]
  have below (s : Run) (mem : s ∈ old) : s.height < added.height ↔ s.height < last.height := by
    rcases List.mem_append.mp mem with hp | lastS
    · rcases levels s hp with lo | hi
      · exact iff_of_true lo (lo.trans lower)
      · exact iff_of_false (lower.trans hi).not_gt hi.not_gt
    · obtain rfl := List.mem_singleton.mp lastS
      exact iff_of_false lower.not_gt (lt_irrefl _)
  have above (s : Run) (mem : s ∈ old) (ne : s ≠ last) :
      added.height < s.height ↔ last.height < s.height := by
    rcases List.mem_append.mp mem with hp | lastS
    · rcases levels s hp with lo | hi
      · exact iff_of_false lo.not_gt (lo.trans lower).not_gt
      · exact iff_of_true (lower.trans hi) hi
    · exact (ne (List.mem_singleton.mp lastS)).elim
  have oldOrder : old.all Run.wellOrdered = true := oldConds.ordered
  have separated (s : Run) (mem : s ∈ past) :
      s.height < min last.height added.height ∨ max last.height added.height < s.height := by
    simpa only [min_eq_right lower.le, max_eq_left lower.le] using levels s mem
  obtain ⟨path, retained⟩ := conditions_snoc_reflected_run oldPath oldConds lower.ne separated
    start direction inside avoidsStart station clear ordered (fun m hm => ((copies m).mp hm).1)
    (fun _ _ _ m hm _ covered => (copies m).mpr ⟨hm, covered⟩)
  have sameVisible (s t : Run) (x : Nat)
      (unblocked : (added.height < t.height ∧ added.covers x = true) →
        (s.height < added.height) →
        old.any (fun q => s.height < q.height && q.height < t.height && q.covers x) = true) :
      visible (old ++ [added]) s t x = visible old s t x := by
    simp only [visible, List.any_append, List.any_cons, List.any_nil, Bool.or_false]
    by_cases between : s.height < added.height ∧ added.height < t.height ∧ added.covers x = true
    · rw [unblocked ⟨between.2.1, between.2.2⟩ between.1]
      simp
    · have misses : (decide (s.height < added.height) && decide (added.height < t.height) &&
          added.covers x) = false := Bool.eq_false_iff.mpr (by simpa [and_assoc] using between)
      rw [misses, Bool.or_false]
  have outsideAdded (s : Run) (sm : s ∈ old) (ne : s ≠ last) (m : Mark) (hm : m ∈ added.marks) :
      visible (old ++ [added]) added s m.1 = false := by
    by_cases smaller : added.height < s.height
    · have hides : (old ++ [added]).any
          (fun q => added.height < q.height && q.height < s.height && q.covers m.1) = true :=
        List.any_eq_true.mpr ⟨last, List.mem_append_left _ oldLast,
          by simp [lower, (above s sm ne).mp smaller, covers ((copies m).mp hm).2]⟩
      simp [visible, hides]
    · simp [visible, smaller]
  have balanced : balancedSegments (old ++ [added]) = true := by
    apply List.all_eq_true.mpr
    intro s sm
    apply List.all_eq_true.mpr
    rintro ⟨a,b⟩ gap
    change (!constrained (old ++ [added]) s a b || visibleBalance (old ++ [added]) s a b == 0) = true
    by_cases covered : constrained (old ++ [added]) s a b = true
    · have zero : visibleBalance (old ++ [added]) s a b = 0 := by
        let region (runs : List Run) (r t : Run) (m : Mark) :=
          decide (a < m.1) && decide (m.1 < b) && visible runs r t m.1
        have noContribution {r t : Run} (none : ∀ m ∈ r.marks,
            a < m.1 → m.1 < b → visible (old ++ [added]) r t m.1 = false) :
            balanceWhere (region (old ++ [added]) r t) r.marks = 0 := by
          unfold balanceWhere
          rw [List.filter_eq_nil_iff.mpr (fun m hm => by
            by_cases lo : a < m.1 <;> by_cases hi : m.1 < b <;>
              simp [region, lo, hi, none m hm])]
          rfl
        have calcOld (r t : Run) (same : ∀ m ∈ r.marks, a < m.1 → m.1 < b →
            visible (old ++ [added]) r s m.1 = visible old r t m.1) :
            balanceWhere (region (old ++ [added]) r s) r.marks =
            balanceWhere (region old r t) r.marks := by
          unfold balanceWhere
          congr 2
          apply List.filter_congr
          intro m hm
          by_cases lo : a < m.1 <;> by_cases hi : m.1 < b <;> simp [region, lo, hi, same m hm]
        have rewriteBalance (t : Run)
            (comparison : ∀ r ∈ old, ∀ m ∈ r.marks, a < m.1 → m.1 < b →
              visible (old ++ [added]) r s m.1 = visible old r t m.1)
            (clear : ∀ m ∈ added.marks, a < m.1 → m.1 < b → visible (old ++ [added]) added s m.1 = false) :
            visibleBalance (old ++ [added]) s a b = visibleBalance old t a b := by
          unfold visibleBalance
          rw [List.map_append, List.sum_append, List.map_congr_left
            (g := fun r => balanceWhere (region old r t) r.marks)
            (fun r rm => calcOld r t (comparison r rm))]
          change _ + (balanceWhere (region (old ++ [added]) added s) added.marks + 0) = _
          rw [noContribution clear]
          simp [region]
        have zeroBalance
            (none : ∀ r ∈ old, ∀ m ∈ r.marks, a < m.1 → m.1 < b →
              visible (old ++ [added]) r s m.1 = false)
            (clear : ∀ m ∈ added.marks, a < m.1 → m.1 < b → visible (old ++ [added]) added s m.1 = false) :
            visibleBalance (old ++ [added]) s a b = 0 := by
          unfold visibleBalance
          rw [List.map_append, List.sum_append,
            List.map_congr_left (g := fun _ => (0 : Int)) (fun r rm => noContribution (none r rm))]
          change _ + (balanceWhere (region (old ++ [added]) added s) added.marks + 0) = _
          rw [noContribution clear]
          simp
        rcases List.mem_append.mp sm with rm | fresh
        · by_cases isLast : s = last
          · subst s
            have clear (m : Mark) (hm : m ∈ added.marks) (lo : a < m.1) (hi : m.1 < b) :
                visible (old ++ [added]) added last m.1 = false :=
              (last.no_point_inside_segment (List.all_eq_true.mp oldOrder last oldLast) gap
                (by simp [Run.points, List.mem_map_of_mem ((copies m).mp hm).1]) ⟨lo, hi⟩).elim
            rcases oldGaps a b gap with full | ⟨empty, transfer⟩
            · apply zeroBalance _ clear
              intro r rm m hm lo hi
              by_cases low : r.height < last.height
              · have hidden : (old ++ [added]).any
                    (fun t => r.height < t.height && t.height < last.height && t.covers m.1) = true :=
                  List.any_eq_true.mpr ⟨added, by simp, by simp [(below r rm).mpr low, lower, full r rm m hm lo hi]⟩
                simp [visible, hidden]
              · simp [visible, low]
            · rw [rewriteBalance last (fun r _ m hm lo hi => sameVisible r last m.1
                (fun h _ => by simp [empty r (by assumption) m hm lo hi] at h)) clear]
              exact balance_of_balancedSegments oldConds.balanced oldLast gap (transfer covered)
          · have transfer : constrained old s a b = true := by
              apply (constrained_iff _ _ _ _).mpr
              intro x lo hi
              obtain ⟨t, tm, height, left, right⟩ := (constrained_iff _ _ _ _).mp covered x lo hi
              rcases List.mem_append.mp tm with tm | fresh
              · exact ⟨t, tm, height, left, right⟩
              · obtain rfl := List.mem_singleton.mp fresh
                exact ⟨last, oldLast, (above s rm isLast).mp height, inside.1.trans left, right.trans_le inside.2⟩
            rw [rewriteBalance s _ (fun m mm _ _ => outsideAdded s rm isLast m mm)]
            · exact balance_of_balancedSegments oldConds.balanced rm gap transfer
            · intro r _ m _ _ _
              apply sameVisible
              rintro ⟨rise, hit⟩ reaches
              exact List.any_eq_true.mpr ⟨last, oldLast,
                by simp [reaches.trans lower, (above s rm isLast).mp rise, covers hit]⟩
        · have isAdded := List.mem_singleton.mp fresh
          subst s
          have clear : ∀ m ∈ added.marks, a < m.1 → m.1 < b → visible (old ++ [added]) added added m.1 = false :=
            fun _ _ _ _ => by simp [visible]
          rcases newGaps a b gap with same | empty
          · rw [rewriteBalance last _ clear]
            · apply balance_of_balancedSegments oldConds.balanced oldLast same
              apply (constrained_iff _ _ _ _).mpr
              intro x ax xb
              obtain ⟨t, tm, level, left, right⟩ := (constrained_iff _ _ _ _).mp covered x ax xb
              have oldT : t ∈ old := by
                rcases List.mem_append.mp tm with oldT | fresh
                · exact oldT
                · obtain rfl := List.mem_singleton.mp fresh
                  exact ((lt_irrefl _) level).elim
              exact ⟨t, oldT, level.trans lower, left, right⟩
            · intro r rm m _ lo hi
              have atAdded : added.covers m.1 = true := by
                have left := (added.point_between_edges ordered (Run.segment_endpoints_mem gap).1).1
                have right := (added.point_between_edges ordered (Run.segment_endpoints_mem gap).2).2
                simp [Run.covers, left.trans lo.le, hi.le.trans right]
              have blockers : old.any (fun q => r.height < q.height && q.height < added.height && q.covers m.1) =
                  old.any (fun q => r.height < q.height && q.height < last.height && q.covers m.1) := by
                apply Bool.eq_iff_iff.mpr
                simp only [List.any_eq_true]
                exact exists_congr fun t => and_congr_right fun tm => by simp only [below t tm]
              simp [visible, atAdded, covers atAdded, below r rm, List.any_append, blockers]
          · exact zeroBalance (fun r rm m hm lo hi => (empty r rm m hm ⟨lo, hi⟩).elim) clear
      simp [zero]
    · simp [show constrained (old ++ [added]) s a b = false from Bool.eq_false_iff.mpr covered]
  exact ⟨path, retained balanced⟩

private theorem balanceWhere_partition_marks (f select : Mark → Bool) (marks : List Mark) :
    balanceWhere f (marks.filter select) + balanceWhere f (marks.filter fun m => !select m) =
      balanceWhere f marks := by
  induction marks with
  | nil => rfl
  | cons m rest ih =>
    cases pick : select m <;> cases count : f m <;>
      simp [balanceWhere, pick, count, balance] at ih ⊢ <;> omega

/-- A reflected run just above the final run takes over its visible
rays within the reflected interval, preserving the old balances. -/
private theorem balanced_snoc_reflected_upper_run {past : List Run} {last added : Run}
    (conditions : RunConditions (past ++ [last]))
    (higher : last.height < added.height)
    (levels : ∀ s ∈ past, s.height < last.height ∨ added.height < s.height)
    (inside : last.left ≤ added.left ∧ added.right ≤ last.right)
    (ordered : added.wellOrdered = true) {select : Mark → Bool}
    (copied : added.marks = (last.marks.filter select).reverse)
    (required : ∀ s ∈ past ++ [last], added.height < s.height → ∀ m ∈ last.marks,
      s.covers m.1 = true → added.covers m.1 = true → m ∈ added.marks)
    (gaps : ∀ a b, (a, b) ∈ added.segments → gapBalance a b last.marks = 0) :
    balancedSegments (past ++ [last] ++ [added]) = true := by
  let old := past ++ [last]
  let extended := old ++ [added]
  have lastOld : last ∈ old := by simp [old]
  have side (r : Run) (mem : r ∈ old) (ne : r ≠ last) :
      r.height < last.height ∨ added.height < r.height := by
    rcases List.mem_append.mp mem with kept | final
    · exact levels r kept
    · exact (ne (List.mem_singleton.mp final)).elim
  have covers {x : Nat} (hit : added.covers x = true) : last.covers x = true := by
    have span : added.left ≤ x ∧ x ≤ added.right := by simpa [Run.covers] using hit
    simp [Run.covers, inside.1.trans span.1, span.2.trans inside.2]
  have above (r : Run) (mem : r ∈ old) : last.height < r.height ↔ added.height < r.height := by
    by_cases final : r = last
    · subst r
      simp [higher.not_gt]
    · have compare := side r mem final
      omega
  have retain (r t : Run) (rm : r ∈ old) (ne : r ≠ last) (x : Nat) :
      visible extended r t x = visible old r t x := by
    by_cases screen : r.height < added.height ∧ added.height < t.height ∧ added.covers x = true
    · have below := (side r rm ne).resolve_right (Nat.not_lt_of_ge screen.1.le)
      have blocker : old.any (fun s => r.height < s.height && s.height < t.height && s.covers x) = true :=
        List.any_eq_true.mpr ⟨last, lastOld, by simp [below, higher.trans screen.2.1, covers screen.2.2]⟩
      simp [visible, extended, List.any_append, blocker]
    · have no : (decide (r.height < added.height) && decide (added.height < t.height) &&
          added.covers x) = false := Bool.eq_false_iff.mpr (by simpa [and_assoc] using screen)
      simp [visible, extended, List.any_append, no]
  have lastVisibility (t : Run) (tm : t ∈ old) (x : Nat) :
      visible extended last t x = (visible old last t x && !added.covers x) := by
    by_cases rises : last.height < t.height
    · simp [visible, extended, List.any_append, rises, (above t tm).mp rises, higher,
        Bool.not_or, Bool.and_assoc]
    · simp [visible, rises]
  have addedVisibility (t : Run) (tm : t ∈ old) (x : Nat) :
      visible extended added t x = visible old last t x := by
    have sameBlockers : old.any (fun r => added.height < r.height && r.height < t.height && r.covers x) =
        old.any (fun r => last.height < r.height && r.height < t.height && r.covers x) := by
      apply Bool.eq_iff_iff.mpr
      simp only [List.any_eq_true]
      exact exists_congr fun r => and_congr_right fun rm => by simp only [above r rm]
    have sameHeight := (above t tm).symm
    simp [visible, extended, List.any_append, sameBlockers, sameHeight]
  apply List.all_eq_true.mpr
  intro t tm
  apply List.all_eq_true.mpr
  rintro ⟨a,b⟩ segment
  change (!constrained extended t a b || visibleBalance extended t a b == 0) = true
  by_cases constrainedNew : constrained extended t a b = true
  · suffices visibleBalance extended t a b = 0 by simp [this]
    rcases List.mem_append.mp tm with kept | new
    · have constrainedOld : constrained old t a b = true := by
        apply (constrained_iff _ _ _ _).mpr
        intro x lo hi
        obtain ⟨r, rm, low, left, right⟩ := (constrained_iff _ _ _ _).mp constrainedNew x lo hi
        rcases List.mem_append.mp rm with oldR | addedR
        · exact ⟨r, oldR, low, left, right⟩
        · obtain rfl := List.mem_singleton.mp addedR
          exact ⟨last, lastOld, higher.trans low, inside.1.trans left, right.trans_le inside.2⟩
      let pred (r : Run) (m : Mark) := a < m.1 && m.1 < b && visible old r t m.1
      let newPart (r : Run) :=
        balanceWhere (fun m => a < m.1 && m.1 < b && visible extended r t m.1) r.marks
      have copyPart : newPart added = balanceWhere (pred last) (last.marks.filter (fun m => added.covers m.1)) := by
        simp only [newPart, addedVisibility t kept, copied, balanceWhere, List.filter_reverse,
          List.map_reverse, balance_reverse, pred, List.filter_filter]
        congr 2
        apply List.filter_congr
        intro m hm
        change (pred last m && select m) = (pred last m && added.covers m.1)
        by_cases seen : pred last m = true
        · simp only [pred, Bool.and_eq_true, decide_eq_true_eq] at seen
          have reaches : last.height < t.height ∧ t.covers m.1 = true := by
            have visibleHere := seen.2
            simp only [visible, Bool.and_eq_true, decide_eq_true_eq] at visibleHere
            exact visibleHere.1
          have same : select m = added.covers m.1 := by
            apply Bool.eq_iff_iff.mpr
            refine ⟨fun yes => ?_, fun hit => ?_⟩
            · have keptMark : m ∈ added.marks := by rw [copied]; simp [hm, yes]
              have bounds := added.mark_inside ordered keptMark
              simp [Run.covers, bounds.1.le, bounds.2.le]
            · have keptMark := required t kept ((above t kept).mp reaches.1) m hm reaches.2 hit
              rw [copied, List.mem_reverse, List.mem_filter] at keptMark
              exact keptMark.2
          rw [same]
        · simp [show pred last m = false from Bool.eq_false_iff.mpr seen]
      have lastPart : newPart last = balanceWhere (pred last) (last.marks.filter fun m => !added.covers m.1) := by
        simp [newPart, balanceWhere, pred, lastVisibility t kept, List.filter_filter, Bool.and_assoc]
      have paired : newPart last + newPart added = balanceWhere (pred last) last.marks := by
        rw [lastPart, copyPart, add_comm, balanceWhere_partition_marks]
      have distinct : last.height ∉ past.map Run.height := by
        have nodup := List.nodup_append.mp (by
          simpa only [List.map_append, List.map_singleton] using conditions.heights :
            ((past.map Run.height) ++ [last.height]).Nodup)
        exact fun mem => nodup.2.2 _ mem _ (by simp) rfl
      have unchanged : past.map newPart = past.map (fun r => balanceWhere (pred r) r.marks) := by
        apply List.map_congr_left
        intro r rm
        have ne : r ≠ last := fun eq => distinct (List.mem_map_of_mem (eq ▸ rm))
        simp only [newPart, pred, retain r t (List.mem_append_left _ rm) ne]
      have previous := balance_of_balancedSegments conditions.balanced kept segment constrainedOld
      unfold visibleBalance at previous
      change (extended.map newPart).sum = 0
      simp only [extended, old, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
        at previous ⊢
      rw [add_assoc, paired, unchanged]
      exact previous
    · have final : t = added := List.mem_singleton.mp new
      subst t
      have coveredPoint (x : Nat) (lo : a < x) (hi : x < b) : added.covers x = true := by
        have first := (added.point_between_edges ordered (Run.segment_endpoints_mem segment).1).1
        have last := (added.point_between_edges ordered (Run.segment_endpoints_mem segment).2).2
        simp [Run.covers, first.trans lo.le, hi.le.trans last]
      have noLow (r : Run) (rm : r ∈ past) : balanceWhere
          (fun m => a < m.1 && m.1 < b && visible extended r added m.1) r.marks = 0 := by
        unfold balanceWhere
        rw [List.filter_eq_nil_iff.mpr]
        · rfl
        intro m mm
        by_cases around : a < m.1 ∧ m.1 < b
        · have blocked : visible extended r added m.1 = false := by
            rcases levels r rm with low | high
            · have screen : extended.any
                  (fun s => r.height < s.height && s.height < added.height && s.covers m.1) = true :=
                  List.any_eq_true.mpr ⟨last, by simp [extended, old],
                    by simp [low, higher, covers (coveredPoint m.1 around.1 around.2)]⟩
              simp [visible, screen]
            · simp [visible, high.not_gt]
          simp [blocked]
        · simpa only [Bool.and_eq_true, decide_eq_true_eq] using
            (fun h : (a < m.1 ∧ m.1 < b) ∧ visible extended r added m.1 = true => around h.1)
      have clear (x : Nat) : extended.any
          (fun r => last.height < r.height && r.height < added.height && r.covers x) = false := by
        apply List.any_eq_false.mpr
        intro r rm
        rcases List.mem_append.mp rm with kept | final
        · rcases List.mem_append.mp kept with before | host
          · rcases levels r before with lo | hi
            · simp [lo.not_gt]
            · simp [hi.not_gt]
          · obtain rfl := List.mem_singleton.mp host
            simp
        · obtain rfl := List.mem_singleton.mp final
          simp
      have visibleLast : balanceWhere
          (fun m => a < m.1 && m.1 < b && visible extended last added m.1) last.marks = gapBalance a b last.marks := by
        unfold balanceWhere gapBalance
        congr 2
        apply List.filter_congr
        intro m _
        by_cases lo : a < m.1 <;> by_cases hi : m.1 < b
        · simp [lo, hi, visible, higher, coveredPoint m.1 lo hi, clear]
        · simp [hi]
        · simp [lo]
        · simp [lo]
      unfold visibleBalance
      simp only [extended, old, List.map_append, List.map_singleton, List.sum_append, List.sum_singleton]
      rw [List.map_congr_left (g := fun _ => (0 : Int)) noLow, visibleLast, gaps a b segment]
      simp [visible, balanceWhere, balance]
  · rw [Bool.eq_false_iff.mpr constrainedNew]
    simp

/-- A west turn reflects the selected rays in the layer just above their run. -/
def Run.balancedWestReflection (last : Run) (stop : Nat) (select : Mark → Bool) : Run :=
  ⟨last.finish, stop, last.height + 1, (last.marks.filter select).reverse⟩

/-- The selected rays divide the reflected interval into balanced gaps.
Any earlier higher run covering a reflected ray's position keeps its match. -/
structure BalancedWestReflection (past : List Run) (last : Run) (stop : Nat) (select : Mark → Bool) : Prop where
  interior : last.left < stop ∧ stop < last.right
  freeLevel : ∀ r ∈ past, r.height < last.height ∨ last.height + 1 < r.height
  fresh : ∀ r ∈ past ++ [last], stop ∉ r.points
  selected : ∀ m ∈ last.marks, select m = true →
    (last.balancedWestReflection stop select).left < m.1 ∧ m.1 < (last.balancedWestReflection stop select).right
  required : ∀ s ∈ past, last.height < s.height → ∀ m ∈ last.marks,
    s.covers m.1 = true → (last.balancedWestReflection stop select).covers m.1 = true → select m = true
  gaps : ∀ a b, (a, b) ∈ (last.balancedWestReflection stop select).segments → gapBalance a b last.marks = 0

theorem BalancedWestReflection.check {past : List Run} {last : Run} {stop : Nat} {select : Mark → Bool}
    (shape : BalancedWestReflection past last stop select) (valid : RayDiagram.check (past ++ [last]) = true) :
    RayDiagram.check (past ++ [last] ++ [last.balancedWestReflection stop select]) = true := by
  let added := last.balancedWestReflection stop select
  let old := past ++ [last]
  have path := RunConnections.of_check valid
  have conditions := RunConditions.of_check valid
  have oldOrder := List.all_eq_true.mp conditions.ordered last (by simp)
  have higher : last.height < added.height := Nat.lt_succ_self _
  have oldSpan := shape.interior
  have ⟨direction, inside, avoids⟩ : added.forward = !last.forward ∧
      (last.left ≤ added.left ∧ added.right ≤ last.right) ∧ added.covers last.start = false := by
    cases heading : last.forward
    · have back := Nat.le_of_not_gt (of_decide_eq_false heading)
      change last.finish ≤ last.start at back
      simp only [Run.left, Run.right, min_eq_right back, max_eq_left back] at oldSpan
      have newHeading : last.finish < stop := oldSpan.1
      simp [added, Run.balancedWestReflection, Run.forward, Run.covers, Run.left, Run.right,
        min_eq_right back, max_eq_left back, min_eq_left newHeading.le, max_eq_right newHeading.le,
        newHeading, oldSpan.2.not_ge, oldSpan.2.le]
    · have fwd := of_decide_eq_true heading
      change last.start < last.finish at fwd
      simp only [Run.left, Run.right, min_eq_left fwd.le, max_eq_right fwd.le] at oldSpan
      have newHeading : stop < last.finish := oldSpan.2
      simp [added, Run.balancedWestReflection, Run.forward, Run.covers, Run.left, Run.right,
        min_eq_left fwd.le, max_eq_right fwd.le, min_eq_right newHeading.le, max_eq_left newHeading.le,
        newHeading.le.not_gt, oldSpan.1.not_ge, oldSpan.1.le]
  have station : stop ∉ stationAbscissas old := by
    intro atEnd
    rcases List.mem_append.mp atEnd with initial | ending
    · obtain ⟨r, hr, atStart⟩ := Option.mem_toList.mp initial |> Option.mem_map.mp
      exact shape.fresh r (List.mem_of_mem_head? hr) (by simp [← atStart, Run.points])
    · obtain ⟨r, hr, finish⟩ := List.mem_map.mp ending
      exact shape.fresh r hr (by simp [← finish, Run.points])
  have clear (r : Run) (rm : r ∈ old) (m : Mark) (mm : m ∈ r.marks) : m.1 ≠ stop := by
    intro eq
    exact shape.fresh r rm (by rw [← eq]; simp [Run.points, List.mem_map_of_mem mm])
  have markRead : added.marksLeftToRight = last.marksLeftToRight.filter select := by
    simp only [Run.marksLeftToRight, direction]
    cases last.forward <;> simp [added, Run.balancedWestReflection, List.filter_reverse]
  have ascending : added.pointsLeftToRight.Pairwise (· < ·) := by
    have oldPoints := last.pointsLeftToRight_increasing oldOrder
    rw [Run.pointsLeftToRight_eq] at oldPoints ⊢
    have sorted := List.pairwise_append.mp (List.pairwise_cons.mp oldPoints).2 |>.1
    rw [markRead, List.pairwise_cons, List.pairwise_append]
    have bounds (m : Mark) (hm : m ∈ last.marksLeftToRight.filter select) : added.left < m.1 ∧ m.1 < added.right := by
      rw [List.mem_filter] at hm
      have oldMark : m ∈ last.marks := by
        cases heading : last.forward <;> simpa [Run.marksLeftToRight, heading] using hm.1
      exact shape.selected m oldMark hm.2
    have width : added.left < added.right := by
      have different : last.finish ≠ stop := by
        have atEdge : last.finish = last.left ∨ last.finish = last.right := by
          rcases le_total last.start last.finish with le | ge
          · exact Or.inr (by simp [Run.right, max_eq_right le])
          · exact Or.inl (by simp [Run.left, min_eq_right ge])
        exact fun eq => atEdge.elim (fun left => oldSpan.1.ne (left.symm.trans eq))
          (fun right => oldSpan.2.ne (eq.symm.trans right))
      exact lt_of_le_of_ne min_le_max (fun equal => different (by
        change min last.finish stop = max last.finish stop at equal
        omega))
    have selectedSub : (last.marksLeftToRight.filter select).Sublist last.marksLeftToRight := List.filter_sublist
    refine ⟨?_, sorted.sublist (selectedSub.map Prod.fst), by simp, ?_⟩
    · intro x hx
      rcases List.mem_append.mp hx with mark | endpoint
      · obtain ⟨m, hm, rfl⟩ := List.mem_map.mp mark
        exact (bounds m hm).1
      · exact (List.mem_singleton.mp endpoint).symm ▸ width
    · intro x hx y hy
      obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hx
      exact (List.mem_singleton.mp hy).symm ▸ (bounds m hm).2
  have ordered : added.wellOrdered = true := by
    apply List.all_eq_true.mpr
    intro p pm
    cases heading : added.forward
    · have points : added.points.Pairwise (fun a b => b < a) :=
        List.pairwise_reverse.mp (by simpa [Run.pointsLeftToRight, heading] using ascending)
      simpa [heading] using rel_of_adjacent points pm
    · have points : added.points.Pairwise (· < ·) := by
        simpa [Run.pointsLeftToRight, heading] using ascending
      simpa [heading] using rel_of_adjacent points pm
  have required (r : Run) (rm : r ∈ old) (above : added.height < r.height)
      (m : Mark) (mm : m ∈ last.marks) (cover : r.covers m.1 = true) (hit : added.covers m.1 = true) :
      m ∈ added.marks := by
    rcases List.mem_append.mp rm with pastRun | finalRun
    · have keep := shape.required r pastRun (higher.trans above) m mm cover hit
      simp [added, Run.balancedWestReflection, mm, keep]
    · obtain rfl := List.mem_singleton.mp finalRun
      exact (higher.not_gt above).elim
  have separated (r : Run) (rm : r ∈ past) :
      r.height < min last.height added.height ∨ max last.height added.height < r.height := by
    rw [min_eq_left higher.le, max_eq_right higher.le]
    exact shape.freeLevel r rm
  obtain ⟨connections, finish⟩ := conditions_snoc_reflected_run path conditions higher.ne.symm separated
    rfl direction inside avoids station clear ordered (fun m hm => by
      exact (List.mem_filter.mp (List.mem_reverse.mp hm)).1) required
  have balanced := balanced_snoc_reflected_upper_run conditions higher shape.freeLevel inside ordered rfl
    required shape.gaps
  apply connections.check (finish balanced)
  have starts := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp valid).1).1
  simp only [simpleCenterline, Bool.and_eq_true] at starts
  cases past <;> simpa using starts.1.1.1.1.1.2

private theorem zip_tail_join {α : Type*} (xs ys : List α) :
    (xs ++ ys).zip (xs ++ ys).tail = xs.zip xs.tail ++
      (xs.getLast?.toList ×ˢ ys.head?.toList) ++ ys.zip ys.tail := by
  induction xs with
  | nil => simp
  | cons x rest ih =>
    cases rest with
    | nil => cases ys <;> simp
    | cons y rest =>
      simpa [List.getLast?_cons_cons] using congrArg (List.cons (x,y)) ih

private theorem append_reflected_turn_on_grid {past' : List Run} {last' : Run} (east : Bool)
    (path : RunConnections (past' ++ [last'])) (conditions : RunConditions (past' ++ [last']))
    (grid : ∀ r ∈ past' ++ [last'], ∀ x ∈ r.points, x % 3 = 0)
    (heightGrid : ∀ r ∈ past' ++ [last'], r.height % 2 = 1)
    (lastBack : last'.forward = false)
    {rays : List Ray} (part : rays <+: (last'.marks.map Prod.snd).reverse) :
    ∃ added, RunConnections (past' ++ [last'] ++ [added]) ∧
      RunConditions (past' ++ [last'] ++ [added]) ∧
      word (past' ++ [last'] ++ [added]) =
        word (past' ++ [last']) ++ [if east then Junction.east else .west] ++ GluingCandidate.valleyLabels rays := by
  let old := past' ++ [last']
  have ordered := List.all_eq_true.mp conditions.ordered last' (by simp)
  obtain ⟨extra, split⟩ := part
  obtain ⟨keep, rest, markSplit, keepLabels, _⟩ := List.map_eq_append_iff.mp
    (by rw [List.map_reverse, ← split] : last'.marks.reverse.map Prod.snd = rays ++ extra)
  let xs := last'.finish :: keep.map Prod.fst
  let ys := rest.map Prod.fst ++ [last'.start]
  let cut := xs.getLast (by simp [xs])
  let added : Run := ⟨last'.finish, cut+1, if east then last'.height-1 else last'.height+1, keep⟩
  have oldPoints : last'.pointsLeftToRight = xs ++ ys := by
    rw [Run.pointsLeftToRight_eq, Run.marksLeftToRight, lastBack]
    simp only [Bool.false_eq_true, ite_false, markSplit]
    have backLe : last'.finish ≤ last'.start := Nat.le_of_not_gt (of_decide_eq_false lastBack)
    simp [xs, ys, Run.left, Run.right, Nat.min_eq_right backLe, Nat.max_eq_left backLe, List.append_assoc]
  have pointOrder : (xs ++ ys).Pairwise (· < ·) := oldPoints ▸ last'.pointsLeftToRight_increasing ordered
  have xsOrder := (List.pairwise_append.mp pointOrder).1
  have across := (List.pairwise_append.mp pointOrder).2.2
  have cutMem : cut ∈ xs := List.getLast_mem (by simp [xs])
  have cutUpper (q : Nat) (qm : q ∈ xs) : q ≤ cut := by
    have split : xs = xs.dropLast ++ [cut] := (List.dropLast_append_getLast (by simp [xs])).symm
    rw [split] at qm
    rcases List.mem_append.mp qm with earlier | terminal
    · exact ((List.pairwise_append.mp (split ▸ xsOrder)).2.2 _ earlier _ (by simp)).le
    · exact (List.mem_singleton.mp terminal).le
  have oldGrid (x : Nat) (xm : x ∈ xs ++ ys) : x % 3 = 0 :=
    grid last' (by simp) x (Run.mem_pointsLeftToRight.mp (oldPoints.symm ▸ xm))
  have cutGrid := oldGrid cut (List.mem_append_left _ cutMem)
  have far (q : Nat) (qm : q ∈ ys) : cut+1 < q := by
    have less := across cut cutMem q qm
    have onGrid := oldGrid q (List.mem_append_right _ qm)
    omega
  have finishBound : cut+1 < last'.start := far last'.start (by simp [ys])
  have backLe : last'.finish ≤ last'.start := Nat.le_of_not_gt (of_decide_eq_false lastBack)
  have left : last'.left = last'.finish := Nat.min_eq_right backLe
  have right : last'.right = last'.start := Nat.max_eq_left backLe
  have startBound : last'.finish ≤ cut := cutUpper _ (by simp [xs])
  have fwd : added.forward = true := decide_eq_true (by change last'.finish < cut+1; omega)
  have eLeft : added.left = last'.finish := Nat.min_eq_left (of_decide_eq_true fwd).le
  have eRight : added.right = cut+1 := Nat.max_eq_right (of_decide_eq_true fwd).le
  have newPoints : added.pointsLeftToRight = xs ++ [cut+1] := by
    simp [Run.pointsLeftToRight, Run.points, fwd, added, xs]
  have newOrdering : added.wellOrdered = true := by
    have pairwise : (xs ++ [cut+1]).Pairwise (· < ·) := by
      rw [List.pairwise_append]
      exact ⟨xsOrder, by simp, fun q qm r rm => (cutUpper q qm).trans_lt
        (by simpa only [List.mem_singleton.mp rm] using Nat.lt_succ_self cut)⟩
    apply List.all_eq_true.mpr
    intro p pm
    have pointsOrder : added.points.Pairwise (· < ·) := by
      rw [← show added.pointsLeftToRight = added.points by simp [Run.pointsLeftToRight, fwd], newPoints]
      exact pairwise
    have rel := rel_of_adjacent pointsOrder pm
    simpa [fwd] using rel
  have stopGrid : added.finish % 3 ≠ 0 := by change (cut+1) % 3 ≠ 0; omega

  have markerGrid (s : Run) (sm : s ∈ old) (m : Mark) (mm : m ∈ s.marks) : m.1 % 3 = 0 :=
    grid s sm _ (by simp [Run.points, List.mem_map_of_mem mm])
  have noOldMark (s : Run) (sm : s ∈ old) (m : Mark) (mm : m ∈ s.marks) : m.1 ≠ added.finish := by
    intro eq
    exact stopGrid (eq ▸ markerGrid s sm m mm)
  have freshStation : added.finish ∉ stationAbscissas old := by
    intro eq
    apply stopGrid
    rcases List.mem_append.mp eq with initial | final
    · obtain ⟨r, hr, hx⟩ := Option.mem_toList.mp initial |> Option.mem_map.mp
      exact hx ▸ grid r (List.mem_of_mem_head? hr) _ (by simp [Run.points])
    · obtain ⟨r, hr, hx⟩ := List.mem_map.mp final
      exact hx ▸ grid r hr _ (by simp [Run.points])
  have copied (m : Mark) : m ∈ added.marks ↔ m ∈ last'.marks ∧ added.covers m.1 = true := by
    have memOriginal : m ∈ last'.marks ↔ m ∈ keep ∨ m ∈ rest := by
      rw [← List.mem_reverse, markSplit, List.mem_append]
    constructor
    · intro hm
      exact ⟨memOriginal.mpr (Or.inl hm), by
        have bounds := added.mark_inside newOrdering hm
        simp [Run.covers, bounds.1.le, bounds.2.le]⟩
    · rintro ⟨hm, hit⟩
      rcases memOriginal.mp hm with atCopy | afterCopy
      · exact atCopy
      · have beyond := far m.1 (by simp [ys, List.mem_map_of_mem afterCopy])
        have bound := (by simpa [Run.covers, eRight] using hit :
          added.left ≤ m.1 ∧ m.1 ≤ cut+1).2
        omega
  have oldSegments : last'.segments = xs.zip xs.tail ++
      (xs.getLast?.toList ×ˢ ys.head?.toList) ++ ys.zip ys.tail := by
    change last'.pointsLeftToRight.zip last'.pointsLeftToRight.tail = _
    rw [oldPoints, zip_tail_join]
  have newSegments : added.segments = xs.zip xs.tail ++ [(cut,cut+1)] := by
    change added.pointsLeftToRight.zip added.pointsLeftToRight.tail = _
    rw [newPoints, zip_tail_push, List.getLast?_eq_some_getLast (by simp [xs])]
    rfl
  have newGaps (a b : Nat) (ab : (a,b) ∈ added.segments) :
      (a,b) ∈ last'.segments ∨ ∀ s ∈ old, ∀ m ∈ s.marks, ¬ (a < m.1 ∧ m.1 < b) := by
    rw [newSegments] at ab
    rcases List.mem_append.mp ab with copy | ending
    · exact Or.inl (oldSegments ▸ List.mem_append_left _ (List.mem_append_left _ copy))
    · have eq := List.mem_singleton.mp ending
      exact Or.inr (fun _ _ _ _ within => by cases eq; omega)
  have lowerAt (a b x : Nat) (covered : constrained (old ++ [added]) last' a b = true)
      (lo : a ≤ x) (hi : x < b) (outside : cut+1 ≤ x) :
      ∃ r ∈ old, r.height < last'.height ∧ r.left ≤ x ∧ x < r.right := by
    obtain ⟨r, rm, lt, l, h⟩ := (constrained_iff _ _ _ _).mp covered x lo hi
    rcases List.mem_append.mp rm with retained | copy
    · exact ⟨r, retained, lt, l, h⟩
    · obtain rfl := List.mem_singleton.mp copy
      exact (h.not_ge (eRight.symm ▸ outside)).elim
  have gridEdge (r : Run) (rm : r ∈ old) : r.left % 3 = 0 :=
    grid r rm _ (by
      rcases le_total r.start r.finish with dir | dir
      · simp [Run.left, Nat.min_eq_left dir, Run.points]
      · simp [Run.left, Nat.min_eq_right dir, Run.points])
  have oldGaps (a b : Nat) (ab : (a,b) ∈ last'.segments) :
      (∀ s ∈ old, ∀ m ∈ s.marks, a < m.1 → m.1 < b → added.covers m.1 = true) ∨
      ((∀ s ∈ old, ∀ m ∈ s.marks, a < m.1 → m.1 < b → added.covers m.1 = false) ∧
        (constrained (old ++ [added]) last' a b = true → constrained old last' a b = true)) := by
    rw [oldSegments] at ab
    rcases List.mem_append.mp ab with leftPart | rightPart
    · rcases List.mem_append.mp leftPart with copied | between
      · have limits := List.of_mem_zip copied
        have endBound := cutUpper b (List.mem_of_mem_tail limits.2)
        have startAt : last'.finish ≤ a := by
          rcases List.mem_cons.mp limits.1 with eq | tail
          · exact eq.symm.le
          · exact ((List.pairwise_cons.mp xsOrder).1 a tail).le
        exact Or.inl (fun _ _ m _ am mb => by
          simp [Run.covers, eLeft, eRight, startAt.trans am.le, Nat.le_succ_of_le (mb.le.trans endBound)])
      · have am := (List.mem_product.mp between).1
        rw [List.getLast?_eq_some_getLast (by simp [xs])] at am
        have eq : a = cut := by simpa [cut] using am
        have ahead := far b (List.mem_of_mem_head? (Option.mem_toList.mp (List.mem_product.mp between).2))
        refine Or.inr ⟨?_, ?_⟩
        · intro s sm m mm low _
          have divisible := markerGrid s sm m mm
          have greater : cut+1 < m.1 := by omega
          simp [Run.covers, eRight, greater.not_ge]
        · intro covered
          apply (constrained_iff _ _ _ _).mpr
          intro x lo hi
          by_cases beyond : cut+1 ≤ x
          · exact lowerAt a b x covered lo hi beyond
          · obtain ⟨r, rm, level, rl, rr⟩ := lowerAt a b (cut+1) covered (by omega) ahead le_rfl
            have gridL := gridEdge r rm
            exact ⟨r, rm, level, by omega, by omega⟩
    · have away := far a (List.of_mem_zip rightPart).1
      refine Or.inr ⟨(fun _ _ m _ am _ => by simp [Run.covers, eRight, (away.trans am).not_ge]), ?_⟩
      intro covered
      apply (constrained_iff _ _ _ _).mpr
      exact fun x lo hi => lowerAt a b x covered lo hi (away.le.trans lo)
  have lastGrid := heightGrid last' (by simp)
  have level (s : Run) (sm : s ∈ past') : s.height + 1 < last'.height ∨ last'.height + 1 < s.height := by
    have oldGrid := heightGrid s (List.mem_append_left _ sm)
    have distinct := List.nodup_append.mp (by
      simpa only [List.map_append, List.map_singleton] using conditions.heights :
        ((past'.map Run.height) ++ [last'.height]).Nodup)
    have ne : s.height ≠ last'.height :=
      distinct.2.2 _ (List.mem_map_of_mem sm) _ (List.mem_cons_self)
    omega
  have inside : last'.left ≤ added.left ∧ added.right ≤ last'.right := by
    simp [left, right, eLeft, eRight, finishBound.le]
  have avoids : added.covers last'.start = false := by simp [Run.covers, eRight, finishBound.not_ge]
  have direction : added.forward = !last'.forward := by simp [fwd, lastBack]
  have good : RunConnections (old ++ [added]) ∧ RunConditions (old ++ [added]) := by
    cases descend : east
    · have higher : last'.height < added.height := by simp [added, descend]
      have levels (s : Run) (sm : s ∈ past') : s.height < last'.height ∨ added.height < s.height := by
        have comparison := level s sm
        simp only [added, descend, Bool.false_eq_true, ite_false]
        omega
      have separated (s : Run) (sm : s ∈ past') :
          s.height < min last'.height added.height ∨ max last'.height added.height < s.height := by
        simpa only [min_eq_left higher.le, max_eq_right higher.le] using levels s sm
      obtain ⟨joined, checked⟩ := conditions_snoc_reflected_run path conditions higher.ne.symm
        separated rfl direction inside avoids freshStation noOldMark newOrdering
        (fun m hm => ((copied m).mp hm).1) (fun _ _ _ m hm _ covered => (copied m).mpr ⟨hm, covered⟩)
      have copyList : added.marks = (last'.marks.filter fun m => added.covers m.1).reverse := by
        rw [← List.filter_reverse, markSplit, List.filter_append, List.filter_eq_self.mpr, List.filter_eq_nil_iff.mpr]
        · simp [added]
        · intro m mm
          have beyond := far m.1 (by simp [ys, List.mem_map_of_mem mm])
          simp [Run.covers, eRight, beyond.not_ge]
        · intro m mm
          exact ((copied m).mp mm).2
      have gaps (a b : Nat) (ab : (a, b) ∈ added.segments) : gapBalance a b last'.marks = 0 := by
        have low := (added.point_between_edges newOrdering (Run.segment_endpoints_mem ab).1).1
        have high := (added.point_between_edges newOrdering (Run.segment_endpoints_mem ab).2).2
        unfold gapBalance balanceWhere
        rw [List.filter_eq_nil_iff.mpr]
        · rfl
        intro m hm between
        simp only [Bool.and_eq_true, decide_eq_true_eq] at between
        have covered : added.covers m.1 = true := by
          simp [Run.covers, low.trans between.1.le, between.2.le.trans high]
        have inCopy := (copied m).mpr ⟨hm, covered⟩
        exact added.no_point_inside_segment newOrdering ab
          (by simp [Run.points, List.mem_map_of_mem inCopy]) between
      exact ⟨joined, checked (balanced_snoc_reflected_upper_run conditions higher levels inside
        newOrdering copyList (fun _ _ _ m hm _ covered => (copied m).mpr ⟨hm, covered⟩) gaps)⟩
    · have lower : added.height < last'.height := by
        simp only [added, descend, ite_true]
        omega
      have levels (s : Run) (sm : s ∈ past') : s.height < added.height ∨ last'.height < s.height := by
        have comparison := level s sm
        simp only [added, descend, ite_true]
        omega
      exact connections_snoc_reflected_lower_run path conditions lower levels
        rfl direction inside avoids freshStation noOldMark newOrdering copied newGaps oldGaps
  have turn : (if added.height < last'.height then Junction.east else .west) =
      (if east then Junction.east else .west) := by
    cases east
    · simp [added]
    · simp only [added, ite_true]
      rw [ite_eq_left (by omega)]
  refine ⟨added, good.1, good.2, ?_⟩
  rw [word_snoc_run, turn]
  change _ ++ _ ++ keep.map (fun (_, ray) => if ray = Ray.north then Junction.north else Junction.south) = _
  rw [show keep.map (fun (_, ray) => if ray = Ray.north then Junction.north else Junction.south) =
      GluingCandidate.valleyLabels (keep.map Prod.snd) by simp [GluingCandidate.valleyLabels, List.map_map, Function.comp_def],
    keepLabels]


private theorem reindex_points (r : Run) (x h : Nat → Nat) :
    (r.reindex x h).points = r.points.map x := by
  simp only [Run.reindex, Run.points, List.map_cons, List.map_append, List.map_map]
  rfl

private theorem reindex_mark_labels (r : Run) (x h : Nat → Nat) :
    ((r.reindex x h).marks.map Prod.snd).reverse = (r.marks.map Prod.snd).reverse := by
  rw [show (r.reindex x h).marks = r.marks.map (fun m : Mark => (x m.1, m.2)) from rfl, List.map_map]
  rfl

private theorem point_le_abscissa_bound {runs : List Run} {r : Run} (mem : r ∈ runs)
    {x : Nat} (point : x ∈ r.points) : x ≤ (abscissas runs).toFinset.sup id :=
  Finset.le_sup (f := id) (List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨r, mem, point⟩))

/-- Append a turn whose new rays reverse a suffix of the terminal run's rays,
in the next free layer above or below it. -/
theorem exists_check_append_reflected_turn {past : List Run} {last : Run}
    (valid : check (past ++ [last]) = true) (east : Bool)
    {rays : List Ray} (part : rays <+: (last.marks.map Prod.snd).reverse) :
    ∃ runs, check runs = true ∧
      word runs = word (past ++ [last]) ++ [if east then Junction.east else .west] ++ GluingCandidate.valleyLabels rays := by
  let scale := Run.reindex (fun x => 3*x) (fun h => 2*h+1)
  let before := past.map scale
  let tip := scale last
  let old := before ++ [tip]
  have oldEq : old = (past ++ [last]).map scale := by simp [old, before, tip]
  have reindex : CoordinateOrder (past ++ [last]) (fun x => 3*x) (fun h => 2*h+1) :=
    ⟨fun _ _ => by omega, fun _ _ => by omega⟩
  have checked : check old = true := oldEq ▸ reindex.check_reindex.trans valid
  have read : word old = word (past ++ [last]) := oldEq ▸ reindex.word_reindex
  have oldMarks : rays <+: (tip.marks.map Prod.snd).reverse :=
    (reindex_mark_labels last (fun x => 3*x) (fun h => 2*h+1)).symm ▸ part
  have grid (r : Run) (mem : r ∈ old) (x : Nat) (xm : x ∈ r.points) : x % 3 = 0 := by
    obtain ⟨s, _, rfl⟩ := List.mem_map.mp (oldEq ▸ mem)
    rw [reindex_points] at xm
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp xm
    omega
  have heights (r : Run) (mem : r ∈ old) : r.height % 2 = 1 := by
    obtain ⟨s, _, rfl⟩ := List.mem_map.mp (oldEq ▸ mem)
    change (2*s.height+1) % 2 = 1
    omega
  have draw {left : List Run} {final : Run}
      (path : RunConnections (left ++ [final])) (conditions : RunConditions (left ++ [final]))
      (coordinates : ∀ r ∈ left ++ [final], ∀ x ∈ r.points, x % 3 = 0)
      (levels : ∀ r ∈ left ++ [final], r.height % 2 = 1)
      (back : final.forward = false)
      (labels : rays <+: (final.marks.map Prod.snd).reverse)
      (wordRead : word (left ++ [final]) = word (past ++ [last])) :
      ∃ runs, check runs = true ∧
        word runs = word (past ++ [last]) ++ [if east then Junction.east else .west] ++ GluingCandidate.valleyLabels rays := by
    obtain ⟨added, joins, valid, spell⟩ :=
      append_reflected_turn_on_grid east path conditions coordinates levels back labels
    let result := left ++ [final] ++ [added]
    let bound := (abscissas result).toFinset.sup id
    have bounds (r : Run) (mem : r ∈ result) (x : Nat) (point : x ∈ r.points) : x ≤ bound :=
      point_le_abscissa_bound mem point
    exact ⟨orientRight result bound, check_orientRight bounds joins valid (by simp [result]),
      (word_orientRight result bound).trans (spell.trans (by rw [wordRead]))⟩
  by_cases back : tip.forward = false
  · exact draw (RunConnections.of_check checked) (RunConditions.of_check checked)
      grid heights back oldMarks read
  · let bound := 3 * (abscissas old).toFinset.sup id
    let reflect := Run.reindex (fun x => bound-x) id
    let reflectedBefore := before.map reflect
    let reflectedTip := reflect tip
    have refEq : reflectedBefore ++ [reflectedTip] = old.map reflect := by
      simp [old, reflectedBefore, reflectedTip]
    have bounds (r : Run) (mem : r ∈ old) (x : Nat) (point : x ∈ r.points) : x ≤ bound := by
      have le := point_le_abscissa_bound mem point
      dsimp [bound]
      omega
    obtain ⟨path, conditions⟩ := reflect_horizontal_conditions bounds
      (RunConnections.of_check checked) (RunConditions.of_check checked)
    have reflectedGrid (r : Run) (mem : r ∈ reflectedBefore ++ [reflectedTip]) (x : Nat)
        (point : x ∈ r.points) : x % 3 = 0 := by
      obtain ⟨s, sm, rfl⟩ := List.mem_map.mp (refEq ▸ mem)
      rw [reindex_points] at point
      obtain ⟨v, vm, rfl⟩ := List.mem_map.mp point
      have gridV := grid s sm v vm
      have le := bounds s sm v vm
      dsimp [bound] at le ⊢
      omega
    have reflectedLevels (r : Run) (mem : r ∈ reflectedBefore ++ [reflectedTip]) :
        r.height % 2 = 1 := by
      obtain ⟨s, sm, rfl⟩ := List.mem_map.mp (refEq ▸ mem)
      exact heights s sm
    have reflectedBack : reflectedTip.forward = false := by
      have tipMem : tip ∈ old := by simp [old]
      have lo := bounds tip tipMem tip.start (by simp [Run.points])
      have hi := bounds tip tipMem tip.finish (by simp [Run.points])
      have forward : tip.forward = true := by cases heading : tip.forward <;> simp_all
      have order := of_decide_eq_true forward
      exact decide_eq_false (by change ¬ bound-tip.start < bound-tip.finish; omega)
    have reflectedPart : rays <+: (reflectedTip.marks.map Prod.snd).reverse :=
      (reindex_mark_labels tip (fun x => bound-x) id).symm ▸ oldMarks
    have reflectedRead : word (reflectedBefore ++ [reflectedTip]) = word (past ++ [last]) :=
      (congrArg word refEq).trans ((word_reflect_horizontal old bound).trans read)
    exact draw (refEq.symm ▸ path) (refEq.symm ▸ conditions) reflectedGrid reflectedLevels
      reflectedBack reflectedPart reflectedRead

/-- Append the reflected descent when the original final run points left. -/
theorem exists_check_append_reflected_descent {past : List Run} {last : Run}
    (valid : check (past ++ [last]) = true) (_backward : last.forward = false)
    {rays : List Ray} (part : rays <+: (last.marks.map Prod.snd).reverse) :
    ∃ runs, check runs = true ∧
      word runs = word (past ++ [last]) ++ [Junction.east] ++ GluingCandidate.valleyLabels rays :=
  exists_check_append_reflected_turn valid true part

end MapFolding.RayDiagram

namespace MapFolding.GluingCandidate

open RayMatching RayDiagram List

/-- A checked prefix can turn west into a balanced reflection of part of
its final run, with earlier higher runs keeping their matches. -/
def BalancedReflectedWestSuffix (w : List Junction) : Prop :=
  ∃ (past : List Run) (last : Run) (stop : Nat) (select : Mark → Bool),
    w = word (past ++ [last]) ++ [Junction.west] ++ valleyLabels ((last.marks.filter select).map Prod.snd).reverse ∧
    check (past ++ [last]) = true ∧ BalancedWestReflection past last stop select

theorem BalancedReflectedWestSuffix.accepted {w : List Junction} (shape : BalancedReflectedWestSuffix w) :
    solveWordCached w = true := by
  obtain ⟨past, last, stop, select, rfl, checked, reflection⟩ := shape
  refine (AcceptedGap.solveWordCached_iff_diagram _).mpr
    ⟨past ++ [last] ++ [last.balancedWestReflection stop select], ?_, reflection.check checked⟩
  rw [word_snoc_run]
  simp [Run.balancedWestReflection, valleyLabels, List.map_reverse, List.map_map, Function.comp_def]

theorem BalancedReflectedWestSuffix.accepted_either_direction {w : List Junction}
    (shape : BalancedReflectedWestSuffix w ∨ BalancedReflectedWestSuffix (reverseWord w)) :
    solveWordCached w = true := by
  rcases shape with direct | backward
  · exact direct.accepted
  · rw [← solveWordCached_reverseWord w]
    exact backward.accepted

/-- A terminal turn whose new rays reverse a suffix of the preceding
run's rays. -/
def ReflectedTurnSuffix (w : List Junction) : Prop :=
  ∃ (front : List Junction) (turn closing : Junction) (rays reflected : List Ray),
    turn.switchWalls = false ∧ closing.switchWalls = false ∧
    reflected <+: rays.reverse ∧
    w = front ++ [turn] ++ valleyLabels rays ++ [closing] ++ valleyLabels reflected

theorem ReflectedTurnSuffix.accepted_of_smaller {w : List Junction}
    (shape : ReflectedTurnSuffix w)
    (smaller : ∀ v, v.length < w.length →
      FlatFoldable (Assignment.fromJunctions false v.get) → solveWordCached v = true)
    (folded : FlatFoldable (Assignment.fromJunctions false w.get)) : solveWordCached w = true := by
  obtain ⟨front, turn, closing, rays, reflected, isTurn, isClosing, part, rfl⟩ := shape
  let core := front ++ [turn] ++ valleyLabels rays
  let continuation := [closing] ++ valleyLabels reflected
  have short : core.length < (front ++ [turn] ++ valleyLabels rays ++ [closing] ++ valleyLabels reflected).length := by
    simp only [core, List.length_append, List.length_singleton]
    omega
  have same : [] ++ (core ++ continuation) =
      front ++ [turn] ++ valleyLabels rays ++ [closing] ++ valleyLabels reflected := by
    simp [core, continuation, List.append_assoc]
  have subword : FlatFoldable (Assignment.fromJunctions false ([] ++ (core ++ continuation)).get) :=
    same.symm ▸ folded
  have accepted := smaller core short (flatFoldable_of_factor false [] core continuation subword)
  obtain ⟨runs, read, checked⟩ := (AcceptedGap.solveWordCached_iff_diagram core).mp accepted
  have nonempty : runs ≠ [] := by intro empty; rw [empty] at checked; cases checked
  obtain ⟨past, last, rfl⟩ : ∃ (past : List Run) (last : Run), runs = past ++ [last] :=
    ⟨runs.dropLast, runs.getLast nonempty, (List.dropLast_append_getLast nonempty).symm⟩
  have marks := final_rays_of_word_suffix isTurn
    (show word (past ++ [last]) = front ++ [turn] ++ valleyLabels rays from read)
  have reflectedPart : reflected <+: (last.marks.map Prod.snd).reverse := by rwa [marks]
  obtain ⟨extended, valid, spells⟩ :=
    exists_check_append_reflected_turn checked (closing == Junction.east) reflectedPart
  have readClosing : (if closing == Junction.east then Junction.east else .west) = closing := by
    cases closing <;> simp_all [Junction.switchWalls]
  rw [read, readClosing] at spells
  exact (AcceptedGap.solveWordCached_iff_diagram _).mpr
    ⟨extended, by simpa [core, List.append_assoc] using spells, valid⟩

theorem ReflectedTurnSuffix.accepted_either_direction_of_smaller {w : List Junction}
    (shape : ReflectedTurnSuffix w ∨ ReflectedTurnSuffix (reverseWord w))
    (smaller : ∀ v, v.length < w.length →
      FlatFoldable (Assignment.fromJunctions false v.get) → solveWordCached v = true)
    (folded : FlatFoldable (Assignment.fromJunctions false w.get)) : solveWordCached w = true := by
  rcases shape with direct | backward
  · exact direct.accepted_of_smaller smaller folded
  · rw [← solveWordCached_reverseWord w]
    refine backward.accepted_of_smaller (fun v small => smaller v ?_)
      ((flatFoldable_iff_reverseWord false w).mp folded)
    simpa only [reverseWord_length] using small

/-- A reflected descent after a prefix with an odd number of turns. -/
def ReflectedDescentSuffix (w : List Junction) : Prop :=
  ∃ (front : List Junction) (turn : Junction) (rays reflected : List Ray),
    turn.switchWalls = false ∧ Odd ((front ++ [turn]).filter (fun j => !j.switchWalls)).length ∧
    reflected <+: rays.reverse ∧
    w = front ++ [turn] ++ valleyLabels rays ++ [Junction.east] ++ valleyLabels reflected

theorem ReflectedDescentSuffix.toReflectedTurnSuffix {w : List Junction}
    (shape : ReflectedDescentSuffix w) : ReflectedTurnSuffix w := by
  obtain ⟨front, turn, rays, reflected, isTurn, _, part, word⟩ := shape
  exact ⟨front, turn, .east, rays, reflected, isTurn, rfl, part, word⟩

theorem ReflectedDescentSuffix.accepted_of_smaller {w : List Junction}
    (shape : ReflectedDescentSuffix w)
    (smaller : ∀ v, v.length < w.length →
      FlatFoldable (Assignment.fromJunctions false v.get) → solveWordCached v = true)
    (folded : FlatFoldable (Assignment.fromJunctions false w.get)) : solveWordCached w = true :=
  shape.toReflectedTurnSuffix.accepted_of_smaller smaller folded

theorem ReflectedDescentSuffix.accepted_either_direction_of_smaller {w : List Junction}
    (shape : ReflectedDescentSuffix w ∨ ReflectedDescentSuffix (reverseWord w))
    (smaller : ∀ v, v.length < w.length →
      FlatFoldable (Assignment.fromJunctions false v.get) → solveWordCached v = true)
    (folded : FlatFoldable (Assignment.fromJunctions false w.get)) : solveWordCached w = true :=
  ReflectedTurnSuffix.accepted_either_direction_of_smaller
    (shape.imp ReflectedDescentSuffix.toReflectedTurnSuffix ReflectedDescentSuffix.toReflectedTurnSuffix) smaller folded

end MapFolding.GluingCandidate
