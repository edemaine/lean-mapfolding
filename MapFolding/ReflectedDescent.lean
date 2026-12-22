import MapFolding.CorrectnessReduction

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

/-- Insert a copy of the final run's first few gaps in the reverse
direction, in a layer immediately below the final run. The new end
gap and the part of the last old gap that it overlaps carry no old
interior marks. -/
private theorem check_snoc_reflected_lower_run {past : List Run} {last added : Run}
    (valid : check (past ++ [last]) = true) (lower : added.height < last.height)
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
    check ((past ++ [last]) ++ [added]) = true := by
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
  have oldOrder := ordered_of_check valid
  have oldPath := RunConnections.of_check valid
  have oldConds := RunConditions.of_check valid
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
              simpa [old] using heights_nodup_of_check valid :
                ((past.map Run.height) ++ [last.height]).Nodup)
            exact dup.2.2 _ (List.mem_map_of_mem same) _ (by simp) rfl
          · obtain ⟨r, _, pair⟩ := List.mem_map.mp edge
            exact atB (congrArg Prod.snd pair).symm
        have lowA := below a am
        have lowB := below b bm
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
        rcases List.mem_append.mp sm with oldS | fresh
        · have nonBetween : ¬ (added.height < s.height ∧ s.height < last.height) :=
            fun bad => (below s oldS).mpr bad.2 |>.not_gt bad.1
          simp [min_eq_right lower.le, max_eq_left lower.le, nonBetween]
        · obtain rfl := List.mem_singleton.mp fresh
          simp [min_eq_right lower.le]
    · intro s sm m hm
      rw [stations, List.mem_append, List.mem_singleton]
      rcases List.mem_append.mp sm with oldS | fresh
      · exact not_or.mpr ⟨oldPath.marks s oldS m hm, clear s oldS m hm⟩
      · obtain rfl := List.mem_singleton.mp fresh
        have used := ((copies m).mp hm).1
        exact not_or.mpr ⟨oldPath.marks last oldLast m used, clear last oldLast m used⟩
  have oldMatch := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp valid).1).2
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
          exact (copies m).mpr ⟨lastMark, reached.2⟩
        · obtain rfl := List.mem_singleton.mp freshS
          exact match_of_matchingRays oldMatch oldLast oldT ((copies m).mp hm).1
            (reached.1.trans lower) reached.2
        · obtain rfl := List.mem_singleton.mp freshS
          obtain rfl := List.mem_singleton.mp freshT
          exact ((lt_irrefl _) reached.1).elim
      simp [reached.1, reached.2, marker]
    · by_cases level : t.height < s.height
      · have noCover : t.covers m.1 = false := Bool.eq_false_iff.mpr (fun yes => reached ⟨level,yes⟩)
        simp [noCover]
      · simp [level]
  have simple := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp valid).1).1
  have marksOrdered : (old ++ [added]).all Run.wellOrdered = true := by
    change old.all Run.wellOrdered = true at oldOrder
    simp [oldOrder, ordered]
  have freshHeight : added.height ∉ old.map Run.height := by
    intro mem
    obtain ⟨r, hr, eq⟩ := List.mem_map.mp mem
    exact (lt_irrefl r.height) ((below r hr).mpr (eq.trans_lt lower) |>.trans_eq eq.symm)
  have heightOrder : ((old ++ [added]).map Run.height).Nodup := by
    rw [List.map_append, List.map_singleton, List.nodup_append]
    exact ⟨heights_nodup_of_check valid, by simp, fun a am b bm eq =>
      freshHeight ((eq.trans (List.mem_singleton.mp bm)) ▸ am)⟩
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
              exact balance_of_check valid oldLast gap (transfer covered)
          · have transfer : constrained old s a b = true := by
              apply (constrained_iff _ _ _ _).mpr
              intro x lo hi
              obtain ⟨t, tm, height, left, right⟩ := (constrained_iff _ _ _ _).mp covered x lo hi
              rcases List.mem_append.mp tm with tm | fresh
              · exact ⟨t, tm, height, left, right⟩
              · obtain rfl := List.mem_singleton.mp fresh
                exact ⟨last, oldLast, (above s rm isLast).mp height, inside.1.trans left, right.trans_le inside.2⟩
            rw [rewriteBalance s _ (fun m mm _ _ => outsideAdded s rm isLast m mm)]
            · exact balance_of_check valid rm gap transfer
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
            · apply balance_of_check valid oldLast same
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
  have newConditions : RunConditions (old ++ [added]) := by
    exact ⟨marksOrdered, heightOrder, matched, balanced⟩
  apply path.check newConditions
  simp only [simpleCenterline, Bool.and_eq_true] at simple
  cases past <;> simpa [old] using simple.1.1.1.1.1.2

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

/-- Reflect a suffix of a backward final run in a layer immediately below
it. The new endpoint lies just beyond the last copied ray. -/
theorem exists_check_append_reflected_descent {past : List Run} {last : Run}
    (valid : check (past ++ [last]) = true) (backward : last.forward = false)
    {rays : List Ray} (part : rays <+: (last.marks.map Prod.snd).reverse) :
    ∃ runs, check runs = true ∧
      word runs = word (past ++ [last]) ++ [.east] ++ GluingCandidate.valleyLabels rays := by
  let scale := Run.reindex (fun x => 3*x) (fun h => 2*h+1)
  let past' := past.map scale
  let last' := scale last
  let old := past' ++ [last']
  have mapped : old = (past ++ [last]).map scale := by simp [old, past', last']
  have reindex : CoordinateOrder (past ++ [last]) (fun x => 3*x) (fun h => 2*h+1) :=
    ⟨fun _ _ => by omega, fun _ _ => by omega⟩
  have checked : check old = true := mapped ▸ reindex.check_reindex.trans valid
  have read : word old = word (past ++ [last]) := mapped ▸ reindex.word_reindex
  have lastBack : last'.forward = false := by
    have order := of_decide_eq_false backward
    exact decide_eq_false (by change ¬ 3*last.start < 3*last.finish; omega)
  have ordered := List.all_eq_true.mp (ordered_of_check checked) last' (by simp [old])
  have labels : (last'.marks.map Prod.snd).reverse = (last.marks.map Prod.snd).reverse := by
    change ((last.marks.map (fun m : Mark => (3*m.1, m.2))).map Prod.snd).reverse =
      (last.marks.map Prod.snd).reverse
    rw [List.map_map]
    rfl
  obtain ⟨extra, split⟩ := part
  obtain ⟨keep, rest, markSplit, keepLabels, _⟩ := List.map_eq_append_iff.mp
    (by rw [List.map_reverse, labels, ← split] : last'.marks.reverse.map Prod.snd = rays ++ extra)
  let xs := last'.finish :: keep.map Prod.fst
  let ys := rest.map Prod.fst ++ [last'.start]
  let cut := xs.getLast (by simp [xs])
  let added : Run := ⟨last'.finish, cut+1, 2*last.height, keep⟩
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
  have grid (r : Run) (rm : r ∈ old) (x : Nat) (xm : x ∈ r.points) : x % 3 = 0 := by
    obtain ⟨s, _, rfl⟩ := List.mem_map.mp (mapped ▸ rm)
    have points : (scale s).points = s.points.map (fun x => 3*x) := by
      simp only [scale, Run.reindex, Run.points, List.map_cons, List.map_append, List.map_map]
      rfl
    rw [points] at xm
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp xm
    omega
  have oldGrid (x : Nat) (xm : x ∈ xs ++ ys) : x % 3 = 0 :=
    grid last' (by simp [old]) x (Run.mem_pointsLeftToRight.mp (oldPoints.symm ▸ xm))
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
  have levels (s : Run) (sm : s ∈ past') : s.height < added.height ∨ last'.height < s.height := by
    obtain ⟨r, rm, rfl⟩ := List.mem_map.mp sm
    have distinct := List.nodup_append.mp (by
      simpa only [List.map_append, List.map_singleton] using heights_nodup_of_check valid :
        ((past.map Run.height) ++ [last.height]).Nodup)
    have ne : r.height ≠ last.height :=
      distinct.2.2 _ (List.mem_map_of_mem rm) _ (List.mem_cons_self)
    have rel := lt_or_gt_of_ne ne
    change 2*r.height+1 < 2*last.height ∨ 2*last.height+1 < 2*r.height+1
    omega
  have lower : added.height < last'.height := Nat.lt_succ_self _
  have good := check_snoc_reflected_lower_run checked lower levels rfl (by simp [fwd, lastBack])
    (by simp [left, right, eLeft, eRight, finishBound.le])
    (by simp [Run.covers, eRight, finishBound.not_ge]) freshStation noOldMark
    newOrdering copied newGaps oldGaps
  refine ⟨old ++ [added], good, ?_⟩
  rw [word_snoc_run, read, ite_eq_left lower]
  change _ ++ _ ++ keep.map (fun (_, ray) => if ray = Ray.north then Junction.north else Junction.south) = _
  rw [show keep.map (fun (_, ray) => if ray = Ray.north then Junction.north else Junction.south) =
      GluingCandidate.valleyLabels (keep.map Prod.snd) by simp [GluingCandidate.valleyLabels, List.map_map, Function.comp_def],
    keepLabels]

private theorem backward_last_of_odd_run_prefix {past : List Run} {last : Run}
    (starts : ((past ++ [last]).head?.map Run.forward).getD false = true)
    (joins : ∀ a b, (a,b) ∈ (past ++ [last]).zip (past ++ [last]).tail →
      a.forward = !b.forward) :
    last.forward = false ↔ Odd past.length := by
  induction past using List.reverseRecOn generalizing last with
  | nil => simp_all
  | append_singleton before former ih =>
    have startFormer : ((before ++ [former]).head?.map Run.forward).getD false = true := by
      cases before <;> simpa using starts
    have previous : former.forward = false ↔ Odd before.length :=
      ih startFormer (fun a b edge => joins a b (by rw [zip_tail_push]; exact List.mem_append_left _ edge))
    have step := joins former last (by rw [zip_tail_push]; simp)
    have turn : last.forward = !former.forward := by rw [step, Bool.not_not]
    rw [turn, List.length_append, List.length_singleton, Nat.odd_iff] at *
    cases heading : former.forward <;> simp [heading] at previous ⊢ <;> omega

end MapFolding.RayDiagram

namespace MapFolding.GluingCandidate

open RayMatching RayDiagram List
/-- An east turn followed by a reflection of some final rays of a prefix
with an odd number of turns. -/
def ReflectedDescentSuffix (w : List Junction) : Prop :=
  ∃ (front : List Junction) (turn : Junction) (rays reflected : List Ray),
    turn.switchWalls = false ∧ Odd ((front ++ [turn]).filter (fun j => !j.switchWalls)).length ∧
    reflected <+: rays.reverse ∧
    w = front ++ [turn] ++ valleyLabels rays ++ [.east] ++ valleyLabels reflected

theorem ReflectedDescentSuffix.accepted_of_smaller {w : List Junction}
    (shape : ReflectedDescentSuffix w)
    (smaller : ∀ v, v.length < w.length →
      FlatFoldable (Assignment.fromJunctions false v.get) → solveWordCached v = true)
    (folded : FlatFoldable (Assignment.fromJunctions false w.get)) : solveWordCached w = true := by
  obtain ⟨front, turn, rays, reflected, isTurn, odd, part, rfl⟩ := shape
  let core := front ++ [turn] ++ valleyLabels rays
  let continuation := [Junction.east] ++ valleyLabels reflected
  have short : core.length < (front ++ [turn] ++ valleyLabels rays ++ [Junction.east] ++ valleyLabels reflected).length := by
    simp only [core, List.length_append, List.length_singleton]
    omega
  have same : [] ++ (core ++ continuation) =
      front ++ [turn] ++ valleyLabels rays ++ [.east] ++ valleyLabels reflected := by
    simp [core, continuation, List.append_assoc]
  have subword : FlatFoldable (Assignment.fromJunctions false ([] ++ (core ++ continuation)).get) :=
    same.symm ▸ folded
  have accepted := smaller core short (flatFoldable_of_factor false [] core continuation subword)
  obtain ⟨runs, read, checked⟩ := (AcceptedGap.solveWordCached_iff_diagram core).mp accepted
  have nonempty : runs ≠ [] := by intro empty; rw [empty] at checked; cases checked
  obtain ⟨past, last, rfl⟩ : ∃ past last, runs = past ++ [last] :=
    ⟨runs.dropLast, runs.getLast nonempty, (List.dropLast_append_getLast nonempty).symm⟩
  have noTurns : (valleyLabels rays).filter (fun j => !j.switchWalls) = [] :=
    List.filter_eq_nil_iff.mpr fun _ mem => by
      obtain ⟨ray, _, rfl⟩ := List.mem_map.mp mem
      cases ray <;> simp [Junction.switchWalls]
  have count := diagram_word_turn_count (past ++ [last])
  rw [read] at count
  simp only [core, List.filter_append, noTurns, List.append_nil, List.length_append, List.length_singleton,
    Nat.add_sub_cancel] at count
  have firstDir : ((past ++ [last]).head?.map Run.forward).getD false = true := by
    have valid := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp checked).1).1
    simp only [simpleCenterline, Bool.and_eq_true] at valid
    exact valid.1.1.1.1.1.2
  have opposite (a b : Run) (edge : (a,b) ∈ (past ++ [last]).zip (past ++ [last]).tail) :
      a.forward = !b.forward := by
    have h := joins_of_check checked edge
    simp only [joins, Bool.and_eq_true] at h
    have ne := bne_iff_ne.mp h.1.2
    cases ha : a.forward <;> cases hb : b.forward <;> simp_all
  have backwards := (backward_last_of_odd_run_prefix firstDir opposite).mpr (count ▸ (by simpa only [List.filter_append, List.length_append] using odd))
  have marks := final_rays_of_word_suffix isTurn (show word (past ++ [last]) = front ++ [turn] ++ valleyLabels rays from read)
  have reflectedPart : reflected <+: (last.marks.map Prod.snd).reverse := by rwa [marks]
  obtain ⟨extended, valid, spells⟩ := exists_check_append_reflected_descent checked backwards reflectedPart
  exact (AcceptedGap.solveWordCached_iff_diagram _).mpr
    ⟨extended, by rw [read] at spells; simpa [core, List.append_assoc] using spells, valid⟩

theorem ReflectedDescentSuffix.accepted_either_direction_of_smaller {w : List Junction}
    (shape : ReflectedDescentSuffix w ∨ ReflectedDescentSuffix (reverseWord w))
    (smaller : ∀ v, v.length < w.length →
      FlatFoldable (Assignment.fromJunctions false v.get) → solveWordCached v = true)
    (folded : FlatFoldable (Assignment.fromJunctions false w.get)) : solveWordCached w = true := by
  rcases shape with direct | backward
  · exact direct.accepted_of_smaller smaller folded
  · rw [← solveWordCached_reverseWord w]
    refine backward.accepted_of_smaller (fun v small => smaller v ?_)
      ((flatFoldable_iff_reverseWord false w).mp folded)
    simpa only [reverseWord_length] using small

end MapFolding.GluingCandidate
