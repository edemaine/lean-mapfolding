import MapFolding.RayPairInsertBalanced

/-! Insert an aligned pair of opposite rays across all runs below a ceiling. -/

namespace MapFolding.RayDiagram

open RayMatching

/-- Insert the same opposite pair in every run that crosses a window
at or below a fixed height. The centerline and its heights are preserved. -/
structure AlignedRayPair (runs : List Run) where
  left : Nat
  right : Nat
  apart : left < right
  ceiling : Nat
  clear : ∀ r ∈ runs, ∀ p ∈ r.points, p < left ∨ right < p
  prefixMarks : Run → List Mark
  suffixMarks : Run → List Mark
  read : ∀ r, r.marks = prefixMarks r ++ suffixMarks r

namespace AlignedRayPair

variable {runs : List Run} (s : AlignedRayPair runs)

def selected (r : Run) : Bool := r.height ≤ s.ceiling && r.covers s.left

def added (r : Run) : List Mark :=
  if r.forward then [(s.left, .north), (s.right, .south)]
  else [(s.right, .south), (s.left, .north)]

def update (r : Run) : Run :=
  {r with marks := if s.selected r then s.prefixMarks r ++ s.added r ++ s.suffixMarks r else r.marks}

def diagram : List Run := runs.map s.update

@[simp] private theorem height_update (r : Run) : (s.update r).height = r.height := rfl
@[simp] private theorem start_update (r : Run) : (s.update r).start = r.start := rfl
@[simp] private theorem finish_update (r : Run) : (s.update r).finish = r.finish := rfl
@[simp] private theorem forward_update (r : Run) : (s.update r).forward = r.forward := rfl
@[simp] private theorem covers_update (r : Run) (x : Nat) :
    (s.update r).covers x = r.covers x := rfl

private def pair (s : AlignedRayPair runs) (r : Run) (mem : r ∈ runs) : IsolatedRayPair runs :=
  ⟨r, mem, s.prefixMarks r, s.suffixMarks r, s.read r, s.left, s.right, s.apart, .north⟩

private theorem update_eq_pair (r : Run) (mem : r ∈ runs) (hit : s.selected r = true) :
    s.update r = (s.pair r mem).update r := by
  simp [update, hit, IsolatedRayPair.update, IsolatedRayPair.marks, pair, added, Ray.reflectRows]
  rfl

private theorem update_of_not_selected (r : Run) (miss : s.selected r = false) :
    s.update r = r := by
  cases r
  simp [update, miss]

private theorem mem_added {r : Run} {m : Mark} :
    m ∈ s.added r ↔ m = (s.left, .north) ∨ m = (s.right, .south) := by
  cases heading : r.forward <;> simp [added, heading, or_comm]

private theorem mem_update {r : Run} {m : Mark} :
    m ∈ (s.update r).marks ↔ m ∈ r.marks ∨ s.selected r = true ∧ m ∈ s.added r := by
  cases hit : s.selected r
  · simp [update, hit]
  · rw [s.read r]
    simp only [update, hit, ↓reduceIte, List.mem_append, true_and]
    tauto

private theorem stations :
    stationAbscissas s.diagram = stationAbscissas runs := by
  simp [stationAbscissas, diagram, Function.comp_def]

private theorem joins_update (a b : Run) :
    joins s.diagram (s.update a) (s.update b) = joins runs a b := by
  simp only [joins, diagram, start_update, finish_update, forward_update, height_update,
    covers_update, List.all_map, Function.comp_def]
  rfl

private theorem visible_update (a b : Run) (x : Nat) :
    visible s.diagram (s.update a) (s.update b) x = visible runs a b x := by
  simp only [visible, diagram, List.any_map, Function.comp_def, height_update, covers_update]
  rfl

private theorem covers_pair (r : Run) (mem : r ∈ runs) :
    r.covers s.left = r.covers s.right :=
  (s.pair r mem).covers_pair_eq s.clear mem

private theorem visible_pair (a b : Run) (ha : a ∈ runs) (hb : b ∈ runs) :
    visible runs a b s.left = visible runs a b s.right :=
  (s.pair a ha).visible_at_pair_eq s.clear hb

private theorem connections (checked : check runs = true) : RunConnections s.diagram := by
  have old := RunConnections.of_check checked
  refine ⟨s.stations ▸ old.stations, ?_, ?_⟩
  · intro a b mem
    unfold diagram at mem
    rw [← List.map_tail, List.zip_map] at mem
    obtain ⟨⟨p, q⟩, adjacent, eq⟩ := List.mem_map.mp mem
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    rw [s.joins_update]
    exact old.connectors _ _ adjacent
  · intro r hr m hm
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hr
    rw [s.stations]
    rcases s.mem_update.mp hm with kept | ⟨_, added⟩
    · exact old.marks q hq m kept
    · intro mem
      obtain ⟨p, hp, point⟩ := IsolatedRayPair.station_mem_old_points mem
      have outside := s.clear p hp m.1 point
      have apart := s.apart
      rcases s.mem_added.mp added with rfl | rfl <;> simp at outside <;> omega

private theorem matched (checked : check runs = true) : matchingRays s.diagram = true := by
  have old := RunConditions.of_check checked
  simp only [matchingRays, diagram, List.all_map, Function.comp_def, List.all_eq_true]
  intro r hr m hm q hq
  change (if decide (q.height < r.height) && q.covers m.1 then
    (s.update q).marks.contains m else true) = true
  split
  · rename_i reaches
    obtain ⟨low, covers⟩ := Bool.and_eq_true_iff.mp reaches
    apply List.contains_iff_mem.mpr
    apply s.mem_update.mpr
    rcases s.mem_update.mp hm with kept | ⟨hit, added⟩
    · exact Or.inl (match_of_matchingRays old.matched hr hq kept (of_decide_eq_true low) covers)
    · refine Or.inr ⟨?_, ?_⟩
      · have bound := of_decide_eq_true (Bool.and_eq_true_iff.mp hit).1
        have lowQ := of_decide_eq_true low
        have left : q.covers s.left = true := by
          rcases s.mem_added.mp added with rfl | rfl
          · exact covers
          · exact (s.covers_pair q hq).trans covers
        simp [selected, show q.height ≤ s.ceiling by omega, left]
      · exact s.mem_added.mpr (s.mem_added.mp added)
  · rfl

private theorem exists_adjacent_through (t : Nat) (xs : List Nat)
    (left : ∃ x ∈ xs, x < t) (right : ∃ x ∈ xs, t < x)
    (clear : t ∉ xs) (ordered : xs.Pairwise (· < ·)) :
    ∃ a b, (a,b) ∈ xs.zip xs.tail ∧ a < t ∧ t < b := by
  induction xs with
  | nil => simp at left
  | cons a tail ih =>
    cases tail with
    | nil =>
      simpa using (show False by
        obtain ⟨b, hb, lo⟩ := left
        obtain ⟨c, hc, hi⟩ := right
        simp at hb hc
        omega)
    | cons b rest =>
      have lo : a < t := by
        obtain ⟨x, hx, lt⟩ := left
        rcases List.mem_cons.mp hx with rfl | hx
        · exact lt
        · exact ((List.pairwise_cons.mp ordered).1 x hx).trans lt
      by_cases hi : t < b
      · exact ⟨a,b,List.mem_cons_self,lo,hi⟩
      have neq : t ≠ b := fun eq => clear (by simp [eq])
      have restLeft : ∃ x ∈ b :: rest, x < t := ⟨b,by simp,by omega⟩
      have restRight : ∃ x ∈ b :: rest, t < x := by
        obtain ⟨x, hx, lt⟩ := right
        exact ⟨x, (List.mem_cons.mp hx).resolve_left (fun eq => lo.asymm (eq ▸ lt)), lt⟩
      obtain ⟨l,r,adjacent,lt,gt⟩ := ih restLeft restRight
        (fun mem => clear (List.mem_cons_of_mem _ mem)) (List.pairwise_cons.mp ordered).2
      exact ⟨l,r,List.mem_cons_of_mem _ adjacent,lt,gt⟩

private theorem window_segment {r : Run} (mem : r ∈ runs)
    (ordered : r.wellOrdered = true) (hit : s.selected r = true) :
    ∃ lo hi, (lo,hi) ∈ r.segments ∧ lo < s.left ∧ s.right < hi := by
  have pointL : r.left ∈ r.pointsLeftToRight := by
    simp [Run.pointsLeftToRight_eq]
  have pointR : r.right ∈ r.pointsLeftToRight := by
    simp [Run.pointsLeftToRight_eq]
  have ⟨lo, hi⟩ : r.left ≤ s.left ∧ s.left ≤ r.right := by
    simpa [Run.covers] using (Bool.and_eq_true_iff.mp hit).2
  have left := s.clear r mem r.left (Run.mem_pointsLeftToRight.mp pointL)
  have right := s.clear r mem r.right (Run.mem_pointsLeftToRight.mp pointR)
  have apart := s.apart
  have absent : s.left ∉ r.pointsLeftToRight := by
    intro atLeft
    have impossible := s.clear r mem s.left (Run.mem_pointsLeftToRight.mp atLeft)
    omega
  obtain ⟨a,b,adjacent,lt,gt⟩ := exists_adjacent_through s.left r.pointsLeftToRight
    ⟨r.left,pointL,by omega⟩ ⟨r.right,pointR,by omega⟩ absent
    (r.pointsLeftToRight_increasing ordered)
  have segment : (a,b) ∈ r.segments := adjacent
  have bend := s.clear r mem b (Run.segment_endpoints_mem segment).2
  exact ⟨a,b,segment,lt,by omega⟩

private theorem part_of_old_segment {r : Run} (mem : r ∈ runs)
    (ordered : r.wellOrdered = true) (updated : (s.update r).wellOrdered = true)
    {a b : Nat} (seg : (a,b) ∈ (s.update r).segments) :
    (a,b) ∈ r.segments ∨ s.selected r = true ∧
      ∃ lo hi, (lo,hi) ∈ r.segments ∧ lo < s.left ∧ s.right < hi ∧ lo ≤ a ∧ b ≤ hi := by
  cases hit : s.selected r
  · exact Or.inl (s.update_of_not_selected r hit ▸ seg)
  · let p := s.pair r mem
    have same := s.update_eq_pair r mem hit
    rw [same] at seg updated
    rcases p.old_segment_or_new_end ordered updated seg with old | ⟨_, new⟩
    · exact Or.inl old
    · obtain ⟨lo,hi,original,left,right⟩ := s.window_segment mem ordered hit
      obtain ⟨ptL,ptR⟩ := Run.segment_endpoints_mem original
      have low := (p.update r).no_point_inside_segment updated seg (p.old_points_update ptL)
      have high := (p.update r).no_point_inside_segment updated seg (p.old_points_update ptR)
      change a = s.left ∨ a = s.right ∨ b = s.left ∨ b = s.right at new
      have apart := s.apart
      exact Or.inr ⟨rfl,lo,hi,original,left,right,by rcases new with h|h|h|h <;> omega,
        by rcases new with h|h|h|h <;> omega⟩

private theorem balance_preserved {r : Run} (mem : r ∈ runs) {a b : Nat}
    (segment : (a,b) ∈ (s.update r).segments)
    (ordered : (s.update r).wellOrdered = true)
    (eligible : (a,b) ∈ r.segments ∨ s.selected r = true) :
    visibleBalance s.diagram (s.update r) a b = visibleBalance runs r a b := by
  have equalInterior : (a < s.left ∧ s.left < b) ↔ (a < s.right ∧ s.right < b) := by
    rcases eligible with old | hit
    · obtain ⟨lo,hi⟩ := Run.segment_endpoints_mem old
      have left := s.clear r mem a lo
      have right := s.clear r mem b hi
      have apart := s.apart
      omega
    · have leftMark : (s.left, Ray.north) ∈ (s.update r).marks :=
        s.mem_update.mpr (Or.inr ⟨hit,s.mem_added.mpr (Or.inl rfl)⟩)
      have rightMark : (s.right, Ray.south) ∈ (s.update r).marks :=
        s.mem_update.mpr (Or.inr ⟨hit,s.mem_added.mpr (Or.inr rfl)⟩)
      have left := (s.update r).no_point_inside_segment ordered segment
        (IsolatedRayPair.point_of_mark leftMark)
      have right := (s.update r).no_point_inside_segment ordered segment
        (IsolatedRayPair.point_of_mark rightMark)
      exact iff_of_false left right
  unfold visibleBalance
  have transport (q : Run) (x : Nat) :
      visible (runs.map s.update) (s.update q) (s.update r) x = visible runs q r x :=
    s.visible_update q r x
  simp only [diagram, List.map_map, Function.comp_def, transport]
  congr 1
  apply List.map_congr_left
  intro q hq
  cases hit : s.selected q
  · rw [s.update_of_not_selected q hit]
  · let selected (m : Mark) := a < m.1 && m.1 < b && visible runs q r m.1
    change balanceWhere selected (s.update q).marks = balanceWhere selected q.marks
    have both : selected (s.left, .north) = selected (s.right, .south) := by
      apply Bool.eq_iff_iff.mpr
      simp only [selected, s.visible_pair q r hq mem, Bool.and_eq_true, decide_eq_true_eq,
        equalInterior]
    let p := s.pair q hq
    have normalized : p.marks = s.added q := by
      simp [p, pair, IsolatedRayPair.marks, added, Ray.reflectRows]
    have balance : balanceWhere selected (s.added q) = 0 := by
      rw [← normalized]
      exact p.pair_balance selected both
    simp only [update, hit, ↓reduceIte, IsolatedRayPair.balanceWhere_append, balance, Int.add_zero]
    rw [← IsolatedRayPair.balanceWhere_append, ← s.read]

private theorem split_intervals {r : Run} (mem : r ∈ runs) (hit : s.selected r = true)
    (ordered : r.wellOrdered = true) (updated : (s.update r).wellOrdered = true)
    {a b lo hi : Nat} (seg : (a,b) ∈ (s.update r).segments) (original : (lo,hi) ∈ r.segments)
    (before : lo < s.left) (after : s.right < hi) (lower : lo ≤ a) (upper : b ≤ hi) :
    (a = lo ∧ b = s.left) ∨ (a = s.left ∧ b = s.right) ∨ (a = s.right ∧ b = hi) := by
  let p := s.pair r mem
  have eq := s.update_eq_pair r mem hit
  rw [eq] at seg updated
  have width := (p.update r).segment_lt updated seg
  have endpoints (c : Nat) (hc : c ∈ (p.update r).points) (loC : lo ≤ c) (hiC : c ≤ hi) :
      c = lo ∨ c = s.left ∨ c = s.right ∨ c = hi := by
    rcases p.new_point_or_old hc with old | ⟨_,added⟩
    · have no := r.no_point_inside_segment ordered original old
      exact (show c = lo ∨ c = hi by omega).imp_right (fun eq => Or.inr (Or.inr eq))
    · exact Or.inr (added.imp_right Or.inl)
  have aCases := endpoints a (Run.segment_endpoints_mem seg).1 lower (width.le.trans upper)
  have bCases := endpoints b (Run.segment_endpoints_mem seg).2 (lower.trans width.le) upper
  have markL : (s.left, Ray.north) ∈ (s.update r).marks :=
    s.mem_update.mpr (Or.inr ⟨hit,s.mem_added.mpr (Or.inl rfl)⟩)
  have markR : (s.right, Ray.south) ∈ (s.update r).marks :=
    s.mem_update.mpr (Or.inr ⟨hit,s.mem_added.mpr (Or.inr rfl)⟩)
  rw [eq] at markL markR
  have noL := (p.update r).no_point_inside_segment updated seg (IsolatedRayPair.point_of_mark markL)
  have noR := (p.update r).no_point_inside_segment updated seg (IsolatedRayPair.point_of_mark markR)
  have apart := s.apart
  omega

private theorem constrained_update (r : Run) (a b : Nat) :
    constrained s.diagram (s.update r) a b = constrained runs r a b := by
  apply Bool.eq_iff_iff.mpr
  simp only [constrained_iff, diagram, List.mem_map]
  constructor
  · intro cover p low high
    obtain ⟨_,⟨q,hq,rfl⟩,below,hlo,hhi⟩ := cover p low high
    exact ⟨q,hq,below,hlo,hhi⟩
  · intro cover p low high
    obtain ⟨q,hq,below,hlo,hhi⟩ := cover p low high
    exact ⟨s.update q,⟨q,hq,rfl⟩,below,hlo,hhi⟩

private theorem visibleBalance_eq_zero_of_no_visible_marks {r : Run} {a b : Nat}
    (empty : ∀ q ∈ runs, ∀ m ∈ q.marks, a < m.1 → m.1 < b → visible runs q r m.1 = false) :
    visibleBalance runs r a b = 0 := by
  unfold visibleBalance
  have none : ∀ q ∈ runs,
      balanceWhere (fun m => a < m.1 && m.1 < b && visible runs q r m.1) q.marks = 0 := by
    intro q hq
    have noMark : q.marks.filter (fun m => a < m.1 && m.1 < b && visible runs q r m.1) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro m hm
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      rintro ⟨⟨lo,hi⟩,seen⟩
      exact Bool.false_ne_true ((empty q hq m hm lo hi).symm.trans seen)
    simp [balanceWhere, noMark, balance]
  rw [show _ = runs.map (fun _ => (0 : Int)) from List.map_congr_left none]
  simp

/-- Inserting synchronized opposite rays preserves the check if every
covered fragment retains zero visible balance. -/
theorem check_diagram_of_split_balances (checked : check runs = true)
    (before : ∀ r, r ∈ runs → s.selected r = true →
      ∀ p ∈ r.start :: (s.prefixMarks r).map Prod.fst,
        if r.forward then p < s.left else s.right < p)
    (after : ∀ r, r ∈ runs → s.selected r = true →
      ∀ p ∈ (s.suffixMarks r).map Prod.fst ++ [r.finish],
        if r.forward then s.right < p else p < s.left)
    (balanced : ∀ r ∈ runs, s.selected r = true → ∀ lo hi,
      (lo,hi) ∈ r.segments → lo < s.left → s.right < hi →
      (constrained runs r lo s.left = true → visibleBalance runs r lo s.left = 0) ∧
      (constrained runs r s.right hi = true → visibleBalance runs r s.right hi = 0)) :
    check s.diagram = true := by
  have old := RunConditions.of_check checked
  have ordered (r : Run) (mem : r ∈ runs) : (s.update r).wellOrdered = true := by
    cases hit : s.selected r
    · rw [s.update_of_not_selected r hit]
      exact List.all_eq_true.mp old.ordered r mem
    · rw [s.update_eq_pair r mem hit]
      exact (s.pair r mem).point_order_update checked (before r mem hit) (after r mem hit)
  have heading : (runs.head?.map Run.forward).getD false = true := by
    have simple := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp checked).1).1
    simp only [simpleCenterline, Bool.and_eq_true] at simple
    exact simple.1.1.1.1.1.2
  refine (s.connections checked).check ⟨?_, ?_, s.matched checked, ?_⟩ ?_
  · simp only [diagram, List.all_map, Function.comp_def, List.all_eq_true]
    exact ordered
  · simpa only [diagram, List.map_map, Function.comp_def, height_update] using old.heights
  · simp only [balancedSegments, diagram, List.all_map, Function.comp_def, List.all_eq_true]
    intro r mem
    rintro ⟨a,b⟩ segment
    change (!constrained s.diagram (s.update r) a b ||
      visibleBalance s.diagram (s.update r) a b == 0) = true
    rcases s.part_of_old_segment mem (List.all_eq_true.mp old.ordered r mem)
        (ordered r mem) segment with kept | ⟨hit,lo,hi,original,left,right,lower,upper⟩
    · rw [s.balance_preserved mem segment (ordered r mem) (Or.inl kept)]
      rw [s.constrained_update]
      exact List.all_eq_true.mp (List.all_eq_true.mp old.balanced r mem) (a,b) kept
    · have interval := s.split_intervals mem hit (List.all_eq_true.mp old.ordered r mem)
        (ordered r mem) segment original left right lower upper
      rw [s.balance_preserved mem segment (ordered r mem) (Or.inr hit),s.constrained_update]
      simp only [Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq]
      by_cases cover : constrained runs r a b = true
      · apply Or.inr
        rcases interval with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        · exact (balanced r mem hit _ _ original left right).1 cover
        · apply visibleBalance_eq_zero_of_no_visible_marks
          intro q hq m hm lo hi
          have outside := s.clear q hq m.1 (IsolatedRayPair.point_of_mark hm)
          omega
        · exact (balanced r mem hit _ _ original left right).2 cover
      · exact Or.inl (Bool.eq_false_iff.mpr cover)
  · simpa only [diagram, List.head?_map, Option.map_map, Function.comp_def, forward_update] using heading

private theorem visibleBalance_eq_of_same_visible_marks {r : Run} {a b lo hi : Nat}
    (same : ∀ q ∈ runs, ∀ m ∈ q.marks, visible runs q r m.1 = true →
      (a < m.1 ∧ m.1 < b ↔ lo < m.1 ∧ m.1 < hi)) :
    visibleBalance runs r a b = visibleBalance runs r lo hi := by
  unfold visibleBalance
  congr 1
  apply List.map_congr_left
  intro q hq
  have filtered :
      q.marks.filter (fun m => a < m.1 && m.1 < b && visible runs q r m.1) =
        q.marks.filter (fun m => lo < m.1 && m.1 < hi && visible runs q r m.1) := by
    apply List.filter_congr
    intro m hm
    cases seen : visible runs q r m.1
    · simp [seen]
    · apply Bool.eq_iff_iff.mpr
      simpa [seen,Bool.and_eq_true] using same q hq m hm seen
  simpa only [balanceWhere] using congrArg (fun ms => balance (ms.map Prod.snd)) filtered

/-- A pair can split a gap if the visible rays are all on one side
and coverage of that side implies coverage of the original gap. -/
theorem check_diagram_of_one_sided_visible_marks (checked : check runs = true)
    (before : ∀ r, r ∈ runs → s.selected r = true →
      ∀ p ∈ r.start :: (s.prefixMarks r).map Prod.fst,
        if r.forward then p < s.left else s.right < p)
    (after : ∀ r, r ∈ runs → s.selected r = true →
      ∀ p ∈ (s.suffixMarks r).map Prod.fst ++ [r.finish],
        if r.forward then s.right < p else p < s.left)
    (safe : ∀ r ∈ runs, s.selected r = true → ∀ lo hi,
      (lo,hi) ∈ r.segments → lo < s.left → s.right < hi →
      ((∀ q ∈ runs, ∀ m ∈ q.marks, lo < m.1 → m.1 < s.left → visible runs q r m.1 = false) ∧
        (constrained runs r s.right hi = true → constrained runs r lo hi = true)) ∨
      ((∀ q ∈ runs, ∀ m ∈ q.marks, s.right < m.1 → m.1 < hi → visible runs q r m.1 = false) ∧
        (constrained runs r lo s.left = true → constrained runs r lo hi = true))) :
    check s.diagram = true := by
  apply s.check_diagram_of_split_balances checked before after
  intro r hr hit lo hi original left right
  have apart := s.apart
  rcases safe r hr hit lo hi original left right with ⟨empty,covered⟩ | ⟨empty,covered⟩
  · refine ⟨fun _ => visibleBalance_eq_zero_of_no_visible_marks empty,?_⟩
    intro cover
    rw [visibleBalance_eq_of_same_visible_marks (lo := lo) (hi := hi)]
    · exact balance_of_check checked hr original (covered cover)
    · intro q hq m hm sees
      have clear := s.clear q hq m.1 (IsolatedRayPair.point_of_mark hm)
      have absent : ¬ (lo < m.1 ∧ m.1 < s.left) := fun ⟨a,b⟩ =>
        Bool.false_ne_true ((empty q hq m hm a b).symm.trans sees)
      omega
  · refine ⟨?_,fun _ => visibleBalance_eq_zero_of_no_visible_marks empty⟩
    intro cover
    rw [visibleBalance_eq_of_same_visible_marks (lo := lo) (hi := hi)]
    · exact balance_of_check checked hr original (covered cover)
    · intro q hq m hm sees
      have clear := s.clear q hq m.1 (IsolatedRayPair.point_of_mark hm)
      have absent : ¬ (s.right < m.1 ∧ m.1 < hi) := fun ⟨a,b⟩ =>
        Bool.false_ne_true ((empty q hq m hm a b).symm.trans sees)
      omega

/-- Inserting synchronized opposite rays preserves the check if every
gap split by the pair has no old ray in its interior at any height. -/
theorem check_diagram (checked : check runs = true)
    (before : ∀ r, r ∈ runs → s.selected r = true →
      ∀ p ∈ r.start :: (s.prefixMarks r).map Prod.fst,
        if r.forward then p < s.left else s.right < p)
    (after : ∀ r, r ∈ runs → s.selected r = true →
      ∀ p ∈ (s.suffixMarks r).map Prod.fst ++ [r.finish],
        if r.forward then s.right < p else p < s.left)
    (empty : ∀ r ∈ runs, s.selected r = true → ∀ a b,
      (a,b) ∈ r.segments → a < s.left → s.right < b →
      ∀ q ∈ runs, ∀ m ∈ q.marks, ¬ (a < m.1 ∧ m.1 < b)) :
    check s.diagram = true := by
  apply s.check_diagram_of_split_balances checked before after
  intro r mem hit lo hi original left right
  constructor
  · intro _
    apply visibleBalance_eq_zero_of_no_visible_marks
    intro q hq m hm loM hiM
    exact (empty r mem hit lo hi original left right q hq m hm ⟨loM,hiM.trans (s.apart.trans right)⟩).elim
  · intro _
    apply visibleBalance_eq_zero_of_no_visible_marks
    intro q hq m hm loM hiM
    exact (empty r mem hit lo hi original left right q hq m hm ⟨(left.trans s.apart).trans loM,hiM⟩).elim

private theorem length_update (r : Run) :
    (s.update r).marks.length % 2 = r.marks.length % 2 := by
  cases hit : s.selected r
  · rw [s.update_of_not_selected r hit]
  · have two : (s.added r).length = 2 := by cases h : r.forward <;> simp [added,h]
    simp only [update, hit, ↓reduceIte, List.length_append, two]
    have len := congrArg List.length (s.read r)
    simp only [List.length_append] at len
    omega

/-- The number of gaps in preceding runs changes by an even amount. -/
theorem preceding_gaps_parity (before : List Run) :
    (((before.map s.update).flatMap
      (fun r => (r.points.zip r.points.tail).map (r.height, ·))).length % 2) =
    ((before.flatMap (fun r => (r.points.zip r.points.tail).map (r.height, ·))).length % 2) := by
  have count (r : Run) :
      ((r.points.zip r.points.tail).map (r.height, ·)).length = r.marks.length + 1 := by
    simp [Run.points]
  induction before with
  | nil => rfl
  | cons r before ih =>
    simp only [List.map_cons, List.flatMap_cons, List.length_append, count]
    have h := s.length_update r
    omega

/-- At a selected run, the indexed left inserted marker has the old
window gap index, with one extra letter on a leftward run. -/
theorem word_at_left_marker {before after : List Run} {r : Run}
    (atRun : runs = before ++ r :: after) (hit : s.selected r = true) :
    let base := ((before.map s.update).flatMap
      (fun q => (q.points.zip q.points.tail).map (q.height, ·))).length
    let k := base + (s.prefixMarks r).length + if r.forward then 0 else 1
    (word s.diagram)[k]? = some .north ∧ (junctionAbscissas s.diagram)[k]? = some s.left := by
  let count (q : Run) := ((q.points.zip q.points.tail).map (q.height, ·)).length
  have len (q : Run) : count q = q.marks.length + 1 := by
    simp [count, Run.points]
  have marker (pre post : List Run) (v : Run) (m : Nat) (c : Nat) (j : Junction)
      (read : (IsolatedRayPair.markWord v.marks)[m]? = some j)
      (atMark : (v.marks.map Prod.fst)[m]? = some c) :
      let k := (pre.map count).sum + m
      (word (pre ++ v :: post))[k]? = some j ∧
        (junctionAbscissas (pre ++ v :: post))[k]? = some c := by
    have within : m < v.marks.length := by
      have valid := List.getElem?_eq_some_iff.mp atMark
      simpa using valid.choose
    induction pre with
    | nil =>
      simp only [List.map_nil,List.sum_nil,Nat.zero_add,List.nil_append]
      simp only [IsolatedRayPair.word_cons, junctionAbscissas]
      have tags : m < (IsolatedRayPair.markWord v.marks).length := by
        simpa [IsolatedRayPair.markWord] using within
      have coords : m < (v.marks.map Prod.fst).length := by simpa using within
      rw [List.append_assoc,List.append_assoc,List.getElem?_append_left tags,List.getElem?_append_left coords]
      exact ⟨read,atMark⟩
    | cons p pre ih =>
      let k := (pre.map count).sum + m
      let tail := pre ++ v :: post
      have data : tail ≠ [] := by simp [tail]
      have remove {α : Type} (xs : List α) (a : α) (ys : List α) :
          (xs ++ [a] ++ ys)[xs.length+1+k]? = ys[k]? := by
        rw [List.getElem?_append_right (by simp)]
        simp
      obtain ⟨a,rest,eq⟩ := List.exists_cons_of_ne_nil data
      have lab : word (p :: tail) =
          IsolatedRayPair.markWord p.marks ++ [if a.height < p.height then .east else .west] ++
            word tail := by rw [eq]; rfl
      have coordinates : junctionAbscissas (p :: tail) =
          p.marks.map Prod.fst ++ [p.finish] ++ junctionAbscissas tail := by rw [eq]; rfl
      change (word (p :: tail))[count p + (pre.map count).sum + m]? = some j ∧
        (junctionAbscissas (p :: tail))[count p + (pre.map count).sum + m]? = some c
      rw [lab, coordinates, len, Nat.add_assoc]
      have a := remove (IsolatedRayPair.markWord p.marks)
        (if a.height < p.height then Junction.east else .west) (word tail)
      have b := remove (p.marks.map Prod.fst) p.finish (junctionAbscissas tail)
      rw [show (IsolatedRayPair.markWord p.marks).length = p.marks.length by simp [IsolatedRayPair.markWord]] at a
      rw [List.length_map] at b
      rw [a,b]
      exact ih
  have mapLen (xs : List Run) : (xs.flatMap (fun r => (r.points.zip r.points.tail).map (r.height, ·))).length =
      (xs.map count).sum := by simp [List.length_flatMap,count]
  dsimp only
  rw [mapLen, show s.diagram = before.map s.update ++ s.update r :: after.map s.update by
    simp [diagram,atRun]]
  rw [Nat.add_assoc]
  apply marker
  · simp only [update, hit, ↓reduceIte, IsolatedRayPair.markWord, List.map_append, List.append_assoc]
    rw [List.getElem?_append_right (by simp)]
    simp only [List.length_map,Nat.add_sub_cancel_left]
    cases h : r.forward <;> simp [added,h]
  · simp only [update, hit, ↓reduceIte, List.map_append, List.append_assoc]
    rw [List.getElem?_append_right (by simp)]
    simp only [List.length_map,Nat.add_sub_cancel_left]
    cases h : r.forward <;> simp [added,h]

/-- Insert the pair into a specified clear window on each selected run. -/
def atWindow (p q : Nat) (apart : p < q) (ceiling : Nat)
    (clear : ∀ r ∈ runs, ∀ a ∈ r.points, a < p ∨ q < a) : AlignedRayPair runs where
  left := p
  right := q
  apart := apart
  ceiling := ceiling
  clear := clear
  prefixMarks r := r.marks.takeWhile (fun m => if r.forward then m.1 < p else q < m.1)
  suffixMarks r := r.marks.dropWhile (fun m => if r.forward then m.1 < p else q < m.1)
  read _ := List.takeWhile_append_dropWhile.symm

private theorem marks_after_dropWhile {ms : List Mark} {pred : Mark → Bool}
    (ordered : ms.Pairwise (fun a b => pred a = false → pred b = false)) :
    ∀ m ∈ ms.dropWhile pred, pred m = false := by
  induction ms with
  | nil => simp
  | cons a rest ih =>
    cases take : pred a
    · simp only [List.dropWhile_cons, take, Bool.false_eq_true, ↓reduceIte]
      intro m mem
      rcases List.mem_cons.mp mem with rfl | later
      · exact take
      · exact (List.pairwise_cons.mp ordered).1 m later take
    · simpa only [List.dropWhile_cons,take,↓reduceIte] using ih (List.pairwise_cons.mp ordered).2

theorem window_bounds (checked : check runs = true) (p q : Nat) (apart : p < q) (ceiling : Nat)
    (clear : ∀ r ∈ runs, ∀ a ∈ r.points, a < p ∨ q < a)
    {r : Run} (mem : r ∈ runs) (hit : (atWindow p q apart ceiling clear).selected r = true) :
    let s := atWindow p q apart ceiling clear
    (∀ a ∈ r.start :: (s.prefixMarks r).map Prod.fst, if r.forward then a < p else q < a) ∧
    (∀ a ∈ (s.suffixMarks r).map Prod.fst ++ [r.finish], if r.forward then q < a else a < p) := by
  let preceding (m : Mark) : Bool := if r.forward then m.1 < p else q < m.1
  have reaches : r.left ≤ p ∧ p ≤ r.right := by
    have cov := (Bool.and_eq_true_iff.mp hit).2
    change (decide (r.left ≤ p) && decide (p ≤ r.right)) = true at cov
    obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp cov
    exact ⟨of_decide_eq_true left,of_decide_eq_true right⟩
  have start := clear r mem r.start (by simp [Run.points])
  have finish := clear r mem r.finish (by simp [Run.points])
  have starts : if r.forward then r.start < p else q < r.start := by
    cases direction : r.forward
    · have cmp : r.finish ≤ r.start := by simpa [Run.forward] using direction
      simp [Run.left,Run.right,min_eq_right cmp,max_eq_left cmp] at reaches ⊢
      omega
    · have cmp : r.start < r.finish := by simpa [Run.forward] using direction
      simp [Run.left,Run.right,min_eq_left cmp.le,max_eq_right cmp.le] at reaches ⊢
      omega
  have finishes : if r.forward then q < r.finish else r.finish < p := by
    cases direction : r.forward
    · have cmp : r.finish ≤ r.start := by simpa [Run.forward] using direction
      simp [Run.left,Run.right,min_eq_right cmp,max_eq_left cmp] at reaches ⊢
      omega
    · have cmp : r.start < r.finish := by simpa [Run.forward] using direction
      simp [Run.left,Run.right,min_eq_left cmp.le,max_eq_right cmp.le] at reaches ⊢
      omega
  have monotone : r.marks.Pairwise (fun a b => preceding a = false → preceding b = false) := by
    apply (Run.marks_in_traversal_order (List.all_eq_true.mp (ordered_of_check checked) r mem)).imp
    intro a b ordered early
    cases direction : r.forward <;> simp [preceding,direction] at ordered early ⊢ <;> omega
  constructor
  · intro a ha
    rcases List.mem_cons.mp ha with rfl | later
    · exact starts
    · obtain ⟨m,member,rfl⟩ := List.mem_map.mp later
      have eq := List.mem_takeWhile_imp (p := preceding) member
      cases direction : r.forward <;> simpa [preceding,direction] using eq
  · intro a ha
    rcases List.mem_append.mp ha with earlier | ending
    · obtain ⟨m,member,rfl⟩ := List.mem_map.mp earlier
      have after := marks_after_dropWhile monotone m member
      have old : m ∈ r.marks := by
        have read := (atWindow p q apart ceiling clear).read r
        rw [read]
        exact List.mem_append_right _ member
      have outside := clear r mem m.1 (IsolatedRayPair.point_of_mark old)
      cases direction : r.forward <;> simp [preceding,direction] at after ⊢ <;> omega
    · obtain rfl := List.mem_singleton.mp ending
      exact finishes

private theorem index_at_point_split (pre : List Nat) (a b : Nat) (post : List Nat) :
    let xs := pre ++ a :: b :: post
    (xs.zip xs.tail)[pre.length]? = some (a,b) := by
  induction pre with
  | nil => rfl
  | cons p pre ih =>
    cases pre <;> exact ih

/-- The original gap split by a selected pair has traversal index
equal to the number of preceding gaps plus the prefix marker count. -/
theorem old_gap_index {before after : List Run} {r : Run} (atRun : runs = before ++ r :: after)
    (lo : ∀ a ∈ r.start :: (s.prefixMarks r).map Prod.fst,
        if r.forward then a < s.left else s.right < a)
    (hi : ∀ a ∈ (s.suffixMarks r).map Prod.fst ++ [r.finish],
        if r.forward then s.right < a else a < s.left) :
    let k := (before.flatMap (fun q => (q.points.zip q.points.tail).map (q.height, ·))).length +
      (s.prefixMarks r).length
    ∃ a b, (if r.forward then a < s.left ∧ s.right < b else b < s.left ∧ s.right < a) ∧
      (runs.flatMap (fun q => (q.points.zip q.points.tail).map (q.height, ·)))[k]? =
        some (r.height,a,b) := by
  let initial := r.start :: (s.prefixMarks r).map Prod.fst
  let final := (s.suffixMarks r).map Prod.fst ++ [r.finish]
  have initialNonempty : initial ≠ [] := by simp [initial]
  have finalNonempty : final ≠ [] := by simp [final]
  let a := initial.getLast initialNonempty
  obtain ⟨b, rest, eq⟩ := List.exists_cons_of_ne_nil finalNonempty
  have ha : a ∈ initial := List.getLast_mem initialNonempty
  have hb : b ∈ final := eq.symm ▸ List.mem_cons_self
  have split : r.points = initial.dropLast ++ a :: b :: rest := by
    have points : r.points = initial ++ final := by
      simp [Run.points, initial, final, s.read r, List.map_append, List.append_assoc]
    rw [points, eq]
    conv_lhs => rw [← List.dropLast_append_getLast initialNonempty]
    simp only [List.append_assoc,List.singleton_append,a]
  have length : initial.dropLast.length = (s.prefixMarks r).length := by simp [initial]
  have label := index_at_point_split initial.dropLast a b rest
  have data :
      ((r.points.zip r.points.tail).map (r.height, ·))[(s.prefixMarks r).length]? =
        some (r.height,a,b) := by
    rw [List.getElem?_map, ← length, split]
    dsimp only at label
    rw [label]
    rfl
  have beforeSide := lo a ha
  have afterSide := hi b hb
  refine ⟨a,b,?_,?_⟩
  · cases h : r.forward <;> simp [h] at beforeSide afterSide ⊢
    · exact ⟨afterSide,beforeSide⟩
    · exact ⟨beforeSide,afterSide⟩
  · rw [congrArg (List.flatMap (fun q => (q.points.zip q.points.tail).map (q.height, ·))) atRun]
    simp only [List.flatMap_append, List.flatMap_cons]
    rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
    rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp data).choose]
    exact data

end AlignedRayPair


end MapFolding.RayDiagram
