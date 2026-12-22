import MapFolding.TerminalTurn
import MapFolding.BlockedStripBalance

/-! Shorten an accepted word by deleting a terminal unmarked run when
the retained drawing still passes the ray checks. -/

namespace MapFolding.RayDiagram

open RayMatching

private theorem check_prefix_of_unchanged_balances {pre post : List Run}
    (checked : check (pre ++ post) = true) (nonempty : pre ≠ [])
    (balances : ∀ top ∈ pre, ∀ {a b : Nat}, (a,b) ∈ top.segments →
      constrained pre top a b = true → visibleBalance (pre ++ post) top a b = visibleBalance pre top a b) : check pre = true := by
  have old := RunConditions.of_check checked
  have conditions : RunConditions pre := by
    constructor
    · exact List.all_eq_true.mpr fun r hr => List.all_eq_true.mp old.ordered r (List.mem_append_left _ hr)
    · exact (List.nodup_append.mp (by simpa only [List.map_append] using old.heights)).1
    · have matched := old.matched
      simp only [matchingRays, List.all_eq_true] at matched ⊢
      intro r hr m hm low hl
      exact matched r (List.mem_append_left _ hr) m hm low (List.mem_append_left _ hl)
    · apply List.all_eq_true.mpr
      intro top ht
      apply List.all_eq_true.mpr
      rintro ⟨a,b⟩ seg
      change (!constrained pre top a b || visibleBalance pre top a b == 0) = true
      by_cases covered : constrained pre top a b = true
      · have still : constrained (pre ++ post) top a b = true := by
          apply (constrained_iff _ _ _ _).mpr
          intro x lo hi
          obtain ⟨r, hr, data⟩ := (constrained_iff _ _ _ _).mp covered x lo hi
          exact ⟨r, List.mem_append_left _ hr, data⟩
        rw [← balances top ht seg covered]
        simp [covered, balance_of_balancedSegments old.balanced (List.mem_append_left _ ht) seg still]
      · simp [Bool.eq_false_iff.mpr covered]
  apply (RunConnections.of_check checked).prefix.check conditions
  have simple := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp checked).1).1
  simp only [simpleCenterline, Bool.and_eq_true] at simple
  have heading := simple.1.1.1.1.1.2
  cases pre <;> simp_all

/-- Delete unmarked final runs when no ray on the retained prefix
passes through a deleted run above its source. Coverage can only
decrease and all retained sightlines are unchanged. -/
theorem check_prefix_of_unmarked_suffix {pre post : List Run} (checked : check (pre ++ post) = true)
    (nonempty : pre ≠ []) (unmarked : ∀ r ∈ post, r.marks = [])
    (clear : ∀ low ∈ pre, ∀ m ∈ low.marks, ∀ r ∈ post, low.height < r.height → r.covers m.1 = false) :
    check pre = true := by
  have sees (low : Run) (hl : low ∈ pre) (top : Run) (m : Mark) (hm : m ∈ low.marks) :
      visible (pre ++ post) low top m.1 = visible pre low top m.1 := by
    have absent : (post.any fun r => low.height < r.height && r.height < top.height && r.covers m.1) = false := by
      apply List.any_eq_false.mpr
      intro r mem
      by_cases higher : low.height < r.height
      · simp [clear low hl m hm r mem higher]
      · simp [higher]
    simp [visible, List.any_append, absent]
  have balances (top : Run) (a b : Nat) :
      visibleBalance (pre ++ post) top a b = visibleBalance pre top a b := by
    unfold visibleBalance
    simp only [List.map_append, List.sum_append]
    have zeros : (post.map fun r => balanceWhere
        (fun (x, _) => a < x && x < b && visible (pre ++ post) r top x) r.marks).sum = 0 := by
      rw [List.map_congr_left (g := fun _ => (0 : Int)) (fun r mem => by
        simp [unmarked r mem, balanceWhere, balance])]
      simp
    rw [zeros, Int.add_zero]
    congr 1
    apply List.map_congr_left
    intro low hl
    unfold balanceWhere
    congr 2
    apply List.filter_congr
    intro m hm
    rw [sees low hl top m hm]
  exact check_prefix_of_unchanged_balances checked nonempty (fun top _ _ _ _ _ => balances top _ _)

private theorem balanceWhere_sum_weights (p : Mark → Bool) (ms : List Mark) :
    balanceWhere p ms = (ms.map (fun m => if p m then m.2.turn else 0)).sum := by
  induction ms with
  | nil => rfl
  | cons m ms ih => cases h : p m <;> simp [balanceWhere, h, balance] at ih ⊢ <;> rw [ih]

private theorem visible_snoc {pre : List Run} (r low top : Run) (x : Nat) :
    visible (pre ++ [r]) low top x =
      (visible pre low top x && !(low.height < r.height && r.height < top.height && r.covers x)) := by
  simp [visible, List.any_append, Bool.not_or, Bool.and_assoc]

private theorem check_prefix_of_unmarked_terminal_of_clear_constrained_gaps {pre : List Run} {r : Run}
    (checked : check (pre ++ [r]) = true) (nonempty : pre ≠ []) (unmarked : r.marks = [])
    (clear : ∀ top ∈ pre, r.height < top.height →
      ∀ a b, (a,b) ∈ top.segments → constrained pre top a b = true →
        ∀ x, a < x → x < b → r.covers x = false) :
    check pre = true := by
  apply check_prefix_of_unchanged_balances checked nonempty
  intro top mem a b seg covered
  simp only [visibleBalance, List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, unmarked, balanceWhere, List.filter_nil, balance, List.map_nil, List.sum_nil, Int.add_zero]
  congr 1
  apply List.map_congr_left
  intro low _
  congr 2
  apply List.filter_congr
  rintro ⟨x, ray⟩ _
  by_cases above : r.height < top.height
  · by_cases left : a < x
    · by_cases right : x < b
      · simp [visible_snoc, clear top mem above a b seg covered x left right]
      · simp [right]
    · simp [left]
  · simp [visible_snoc, above]

/-- A terminal unmarked run may be deleted when every retained run
above it is unconstrained after deletion. All other balances are unchanged. -/
theorem check_prefix_of_unconstrained_upper_runs {pre : List Run} {r : Run}
    (checked : check (pre ++ [r]) = true) (nonempty : pre ≠ []) (unmarked : r.marks = [])
    (free : ∀ top ∈ pre, r.height < top.height →
      ∀ a b, (a,b) ∈ top.segments → constrained pre top a b = false) :
    check pre = true := by
  apply check_prefix_of_unmarked_terminal_of_clear_constrained_gaps checked nonempty unmarked
  intro top mem above a b seg covered
  exact (Bool.false_ne_true ((free top mem above a b seg).symm.trans covered)).elim

/-- Deleting an unmarked terminal run preserves the ray checks when
it is horizontally disjoint from every run above it. -/
theorem check_prefix_of_unmarked_terminal_separate_from_upper_runs {pre : List Run} {r : Run}
    (checked : check (pre ++ [r]) = true) (nonempty : pre ≠ []) (unmarked : r.marks = [])
    (separate : ∀ top ∈ pre, r.height < top.height → r.right ≤ top.left ∨ top.right ≤ r.left) :
    check pre = true := by
  apply check_prefix_of_unmarked_terminal_of_clear_constrained_gaps checked nonempty unmarked
  intro top mem above a b seg _ x lo hi
  have ordered := List.all_eq_true.mp (ordered_of_check checked) top (List.mem_append_left _ mem)
  obtain ⟨first, last⟩ := top.segment_endpoints_mem seg
  have left := (top.point_between_edges ordered first).1.trans_lt lo
  have right := hi.trans_le (top.point_between_edges ordered last).2
  rcases separate top mem above with before | after
  · simp [Run.covers, Nat.not_le_of_gt (before.trans_lt left)]
  · simp [Run.covers, Nat.not_le_of_gt (right.trans_le after)]

private theorem upper_of_hidden_ray {pre : List Run} {r low top : Run} {x : Nat}
    (seen : visible pre low top x = true) (hidden : visible (pre ++ [r]) low top x = false) :
    visible (pre ++ [r]) low r x = true := by
  have blocks : low.height < r.height ∧ r.height < top.height ∧ r.covers x = true := by
    rw [visible_snoc r low top x, seen] at hidden
    simpa [and_assoc] using hidden
  have clear : (pre.any fun s => low.height < s.height && s.height < top.height && s.covers x) = false := by
    have ok := seen
    simp only [visible, Bool.and_eq_true, Bool.not_eq_true'] at ok
    exact ok.2
  have under : (pre.any fun s => low.height < s.height && s.height < r.height && s.covers x) = false := by
    apply List.any_eq_false.mpr
    intro s mem yes
    simp only [Bool.and_eq_true, decide_eq_true_eq] at yes
    exact List.any_eq_false.mp clear s mem (by simp [yes.1.1, yes.1.2.trans blocks.2.1, yes.2])
  rw [visible_snoc r low r x]
  simp [visible, under, blocks.1, blocks.2.2]

private theorem visible_upper_eq {pre : List Run} (distinct : (pre.map Run.height).Nodup)
    {low a b : Run} (am : a ∈ pre) (bm : b ∈ pre) {x : Nat}
    (toA : visible pre low a x = true) (toB : visible pre low b x = true) : a = b := by
  have noCross {a b : Run} (am : a ∈ pre) (ab : a.height < b.height)
      (first : visible pre low a x = true) (second : visible pre low b x = true) : False := by
    simp only [visible, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at first second
    exact List.any_eq_false.mp second.2 a am (by simp [first.1.1, ab, first.1.2])
  rcases lt_trichotomy a.height b.height with ab | eq | ba
  · exact (noCross am ab toA toB).elim
  · exact List.inj_on_of_nodup_map distinct am bm eq
  · exact (noCross bm ba toB toA).elim

/-- Remove an unmarked covered terminal run if all rays it hides become
visible to one retained gap. The receiving gap gains exactly the zero
balance of the deleted run. -/
theorem check_prefix_of_unmarked_terminal_one_ceiling {pre : List Run} {r cap : Run}
    (checked : check (pre ++ [r]) = true) (unmarked : r.marks = [])
    (capMem : cap ∈ pre) (below : r.height < cap.height) {lo hi : Nat} (capGap : (lo,hi) ∈ cap.segments)
    (covered : constrained (pre ++ [r]) r r.left r.right = true)
    (receives : ∀ s ∈ pre, ∀ m ∈ s.marks, r.left < m.1 → m.1 < r.right →
      visible (pre ++ [r]) s r m.1 = true → lo < m.1 ∧ m.1 < hi ∧ visible pre s cap m.1 = true) :
    check pre = true := by
  have sole : r.segments = [(r.left,r.right)] := by
    simp only [Run.segments, Run.forward, Run.points, unmarked, List.map_nil, Run.left, Run.right,
      Nat.min_def, Nat.max_def]
    split <;> simp_all <;> omega
  have rBal := balance_of_check checked (List.mem_append_right pre (List.mem_singleton_self r))
    (by simp [sole]) covered
  have distinct : (pre.map Run.height).Nodup :=
    (List.nodup_append.mp (by simpa only [List.map_append] using heights_nodup_of_check checked)).1
  refine check_prefix_of_unchanged_balances checked (List.ne_nil_of_mem capMem) ?_
  intro top ht a b seg _
  let reads (runs : List Run) (u : Run) (l h : Nat) (s : Run) (m : Mark) :=
    l < m.1 && m.1 < h && visible runs s u m.1
  let routed (s : Run) (m : Mark) :=
    decide (top = cap ∧ a = lo ∧ b = hi) && reads (pre ++ [r]) r r.left r.right s m
  have wasVisible (s : Run) (m : Mark) :
      reads (pre ++ [r]) top a b s m = true → reads pre top a b s m = true := by
    simp only [reads, Bool.and_eq_true, decide_eq_true_eq]
    rintro ⟨bounds, seen⟩
    rw [visible_snoc r s top m.1] at seen
    exact ⟨bounds, (Bool.and_eq_true_iff.mp seen).1⟩
  have routed_iff (s : Run) (sm : s ∈ pre) (m : Mark) (hm : m ∈ s.marks) :
      routed s m = true ↔ reads pre top a b s m = true ∧ reads (pre ++ [r]) top a b s m = false := by
    constructor
    · simp only [routed, Bool.and_eq_true, decide_eq_true_eq, reads]
      rintro ⟨⟨rfl,rfl,rfl⟩, ⟨bounds, seen⟩⟩
      obtain ⟨lo, hi, now⟩ := receives s sm m hm bounds.1 bounds.2 seen
      have low : s.height < r.height := by
        simp only [visible, Bool.and_eq_true, decide_eq_true_eq] at seen
        exact seen.1.1
      have onRun : r.covers m.1 = true := by simp [Run.covers, bounds.1.le, bounds.2.le]
      exact ⟨⟨⟨lo,hi⟩,now⟩, by simp [lo, hi, visible_snoc r s top m.1, low, below, onRun]⟩
    · intro h
      have ⟨bounds, now⟩ : (a < m.1 ∧ m.1 < b) ∧ visible pre s top m.1 = true := by
        simpa only [reads, Bool.and_eq_true, decide_eq_true_eq] using h.1
      have no : visible (pre ++ [r]) s top m.1 = false := by
        simpa [reads, bounds.1, bounds.2] using h.2
      have cover : r.covers m.1 = true := by
        rw [visible_snoc r s top m.1, now] at no
        have blocks : (s.height < r.height ∧ r.height < top.height) ∧ r.covers m.1 = true := by
          simpa using no
        exact blocks.2
      have range := s.mark_inside_cover_of_check checked (List.mem_append_left _ sm)
        (List.mem_append_right pre (List.mem_singleton_self r)) hm cover
      have seesR := upper_of_hidden_ray now no
      obtain ⟨left,right,atCap⟩ := receives s sm m hm range.1 range.2 seesR
      have eq := visible_upper_eq distinct ht capMem now atCap
      subst top
      have sameSegment : (a,b) = (lo,hi) := by
        by_contra different
        have ordered := List.all_eq_true.mp (ordered_of_check checked) cap (List.mem_append_left _ capMem)
        rcases cap.segments_separated ordered seg capGap different with sep | sep <;> omega
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj sameSegment
      simp [routed, reads, range.1, range.2, seesR]
  have balances (s : Run) (sm : s ∈ pre) :
      balanceWhere (reads pre top a b s) s.marks =
      balanceWhere (reads (pre ++ [r]) top a b s) s.marks + balanceWhere (routed s) s.marks := by
    simp only [balanceWhere_sum_weights, ← List.sum_map_add]
    congr 1
    apply List.map_congr_left
    intro m hm
    have routing := routed_iff s sm m hm
    have retained := wasVisible s m
    cases old : reads (pre ++ [r]) top a b s m
    · cases new : reads pre top a b s m
      · have noRoute : routed s m = false := Bool.eq_false_iff.mpr fun yes =>
          Bool.noConfusion (new.symm.trans (routing.mp yes).1)
        simp [noRoute]
      · have route := routing.mpr ⟨new,old⟩
        simp [route]
    · have new := retained old
      have noRoute : routed s m = false := Bool.eq_false_iff.mpr fun yes =>
        Bool.noConfusion (old.symm.trans (routing.mp yes).2)
      simp [new, noRoute]
  have dropTerm (u : Run) (l h : Nat) :
      visibleBalance (pre ++ [r]) u l h = (pre.map fun s => balanceWhere (reads (pre ++ [r]) u l h s) s.marks).sum := by
    simp [visibleBalance, reads, unmarked, balanceWhere, balance]
  have transfer : visibleBalance pre top a b =
      visibleBalance (pre ++ [r]) top a b + (pre.map fun s => balanceWhere (routed s) s.marks).sum := by
    rw [dropTerm top a b, ← List.sum_map_add]
    change (pre.map fun s => balanceWhere (reads pre top a b s) s.marks).sum = _
    congr 1
    exact List.map_congr_left balances
  have zero : (pre.map fun s => balanceWhere (routed s) s.marks).sum = 0 := by
    by_cases same : top = cap ∧ a = lo ∧ b = hi
    · simpa [dropTerm r r.left r.right, routed, same] using rBal
    · simp [routed, same, balanceWhere, balance]
  rw [transfer, zero, Int.add_zero]

/-- A covered unmarked terminal run beneath a single unobstructed
segment can be dropped. Its released rays all reach that segment. -/
theorem check_prefix_of_unmarked_terminal_in_strip {pre : List Run} {r cap : Run}
    (checked : check (pre ++ [r]) = true) (unmarked : r.marks = [])
    (capMem : cap ∈ pre) (below : r.height < cap.height) {lo hi : Nat} (capGap : (lo,hi) ∈ cap.segments)
    (bounds : lo ≤ r.left ∧ r.right ≤ hi)
    (covered : constrained (pre ++ [r]) r r.left r.right = true)
    (clear : ∀ t ∈ pre, r.height < t.height → t.height < cap.height →
      ∀ x, r.left < x → x < r.right → t.covers x = false) : check pre = true := by
  apply check_prefix_of_unmarked_terminal_one_ceiling checked unmarked capMem below capGap covered
  intro s sm m hm left right seen
  have ends := cap.segment_endpoints_mem capGap
  have ordered := List.all_eq_true.mp (ordered_of_check checked) cap (List.mem_append_left _ capMem)
  have l := (cap.point_between_edges ordered ends.1).1.trans (bounds.1.trans left.le)
  have u := (right.le.trans bounds.2).trans (cap.point_between_edges ordered ends.2).2
  refine ⟨bounds.1.trans_lt left, right.trans_le bounds.2, ?_⟩
  have both := heights_nodup_of_check checked
  rw [List.map_append, List.nodup_append] at both
  simp only [visible, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at seen ⊢
  refine ⟨⟨seen.1.1.trans below, by simp [Run.covers, l, u]⟩, ?_⟩
  apply List.any_eq_false.mpr
  intro t tm blocks
  simp only [Bool.and_eq_true, decide_eq_true_eq] at blocks
  have ne : t.height ≠ r.height := by
    intro eq
    exact both.2.2 _ (List.mem_map_of_mem tm) _ (by simp) eq
  rcases lt_or_gt_of_ne ne with under | above
  · exact List.any_eq_false.mp seen.2 t (List.mem_append_left _ tm) (by simp [blocks.1.1, under, blocks.2])
  · exact Bool.false_ne_true ((clear t tm above blocks.1.2 _ left right).symm.trans blocks.2)

/-- A terminal run within the only higher gap can be removed. If
that gap remains covered, the removed run was covered too and
releases a balanced set of rays. -/
theorem check_prefix_of_unmarked_terminal_beneath_only_ceiling {pre : List Run} {r cap : Run}
    (checked : check (pre ++ [r]) = true) (unmarked : r.marks = [])
    (capMem : cap ∈ pre) (below : r.height < cap.height) {lo hi : Nat}
    (capGap : cap.segments = [(lo, hi)]) (bounds : lo ≤ r.left ∧ r.right ≤ hi)
    (onlyUpper : ∀ t ∈ pre, r.height < t.height → t = cap) :
    check pre = true := by
  by_cases covered : constrained (pre ++ [r]) r r.left r.right = true
  · apply check_prefix_of_unmarked_terminal_in_strip checked unmarked capMem below
      (by simp [capGap]) bounds covered
    intro t tm above lower
    exact (lower.ne (congrArg Run.height (onlyUpper t tm above))).elim
  · apply check_prefix_of_unconstrained_upper_runs checked (List.ne_nil_of_mem capMem) unmarked
    intro t tm above a b segment
    have eq := onlyUpper t tm above
    subst t
    rw [capGap] at segment
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.mem_singleton.mp segment)
    apply Bool.eq_false_iff.mpr
    intro retained
    apply covered
    refine (constrained_iff _ _ _ _).mpr fun x loX hiX => ?_
    obtain ⟨s, sm, belowCap, left, right⟩ := (constrained_iff _ _ _ _).mp retained x
      (bounds.1.trans loX) (hiX.trans_le bounds.2)
    have different : s.height ≠ r.height := by
      have distinct := heights_nodup_of_check checked
      rw [List.map_append, List.nodup_append] at distinct
      exact distinct.2.2 _ (List.mem_map_of_mem sm) _ (by simp)
    have low : s.height < r.height := lt_of_le_of_ne (by
      by_contra! higher
      exact belowCap.ne (congrArg Run.height (onlyUpper s sm higher))) different
    exact ⟨s, List.mem_append_left _ sm, low, left, right⟩

end MapFolding.RayDiagram

namespace MapFolding.GluingCandidate

open RayDiagram

/-- A witness whose last run can be removed while retaining a
checked drawing. -/
def PrunableLastTurn (w : List Junction) : Prop :=
  ∃ (pre : List Run) (r : Run), pre ≠ [] ∧ r.marks = [] ∧ word (pre ++ [r]) = w ∧
    check (pre ++ [r]) = true ∧
    ((∀ s : Segment (pre ++ [r]), s.run = r → s.IsTop) ∨
      (∀ low ∈ pre, ∀ mark ∈ low.marks, low.height < r.height → r.covers mark.1 = false) ∨
      (∃ cap ∈ pre, ∃ lo hi, r.height < cap.height ∧ (lo,hi) ∈ cap.segments ∧
        (lo ≤ r.left ∧ r.right ≤ hi) ∧ constrained (pre ++ [r]) r r.left r.right = true ∧
        ∀ t ∈ pre, r.height < t.height → t.height < cap.height →
          ∀ x, r.left < x → x < r.right → t.covers x = false) ∨
      check pre = true)

private theorem PrunableLastTurn.exists_shorter {w : List Junction} (shape : PrunableLastTurn w) (first : Bool) :
    ∃ short : List Junction, short.length < w.length ∧ solveWordCached short = true ∧
      (FlatFoldable (Assignment.fromJunctions first short.get) → FlatFoldable (Assignment.fromJunctions first w.get)) := by
  obtain ⟨pre, r, nonempty, empty, rfl, checked, removable⟩ := shape
  have prefixChecked : check pre = true := by
    rcases removable with maximal | clear | ⟨cap, capMem, lo, hi, below, gap, bounds, covered, clear⟩ | valid
    · exact check_prefix_of_maximal_final_run checked nonempty maximal
    · apply check_prefix_of_unmarked_suffix (post := [r]) checked nonempty
      · intro s mem
        obtain rfl := List.mem_singleton.mp mem
        exact empty
      · intro low mem m marked s here high
        obtain rfl := List.mem_singleton.mp here
        exact clear low mem m marked high
    · exact check_prefix_of_unmarked_terminal_in_strip checked empty capMem below gap bounds covered clear
    · exact valid
  obtain ⟨before, last, rfl⟩ : ∃ before last, pre = before ++ [last] :=
    ⟨pre.dropLast, pre.getLast nonempty, (List.dropLast_append_getLast nonempty).symm⟩
  have read := word_snoc_unmarked before last r empty
  let turn := if r.height < last.height then Junction.east else .west
  have kind : turn = .east ∨ turn = .west := by dsimp [turn]; split <;> simp
  refine ⟨word (before ++ [last]), ?_, ?_, ?_⟩
  · rw [read]
    simp
  · exact (AcceptedGap.solveWordCached_iff_diagram _).mpr ⟨_, rfl, prefixChecked⟩
  · intro folded
    let fold (u : List Junction) := FlatFoldable (Assignment.fromJunctions first u.get)
    change fold _
    rw [read]
    exact (flatFoldable_iff_append_terminal_turns first _ [turn] (by simpa using kind)).mpr folded

/-- Either traversal direction may end with a removable unmarked run. -/
def PrunableTerminalTurn (w : List Junction) : Prop :=
  PrunableLastTurn w ∨ PrunableLastTurn (reverseWord w)

/-- A removable terminal turn reduces soundness to a shorter accepted
word, without requiring the remaining drawing to have the same end run. -/
theorem PrunableTerminalTurn.exists_shorter {w : List Junction} (shape : PrunableTerminalTurn w) (first : Bool) :
    ∃ short : List Junction, short.length < w.length ∧ solveWordCached short = true ∧
      (FlatFoldable (Assignment.fromJunctions first short.get) → FlatFoldable (Assignment.fromJunctions first w.get)) := by
  rcases shape with last | firstTurn
  · exact last.exists_shorter first
  · obtain ⟨short, smaller, accepted, folded⟩ := firstTurn.exists_shorter first
    exact ⟨short, by simpa [reverseWord] using smaller, accepted,
      fun layout => (flatFoldable_iff_reverseWord first w).mpr (folded layout)⟩

end MapFolding.GluingCandidate
