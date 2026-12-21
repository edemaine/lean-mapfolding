import MapFolding.RaySplice
import MapFolding.BoundaryFiniteCaps

/-! Inserting two same-sign turns inside an existing horizontal gap. -/

namespace MapFolding.RayDiagram

open RayMatching

private structure TurnPairInsertion where
  before : List Run
  run : Run
  after : List Run
  cut : Nat
  east : Bool

namespace TurnPairInsertion

variable (s : TurnPairInsertion)

private def old : List Run := s.before ++ s.run :: s.after
private def x (t : Nat) : Nat := 6*t
private def y (v : Nat) : Nat := 3*v+2
private def lower (t : Nat) : Nat := x t+2
private def upper (t : Nat) : Nat := x t+4
private def probe (t : Nat) : Nat := x t+5

private def lift (r : Run) : Run := r.reindex x y

private def startCut : Nat := if s.run.forward then upper s.cut else lower s.cut
private def endCut : Nat := if s.run.forward then lower s.cut else upper s.cut

private def level (offset : Nat) : Nat :=
  if s.east then y s.run.height-offset else y s.run.height+offset

private def earlyMark (m : Mark) : Bool :=
  if s.run.forward then m.1 ≤ s.cut else s.cut < m.1

private def early : Run :=
  ⟨x s.run.start, s.startCut, s.level 0,
    (s.run.marks.filter s.earlyMark).map (fun m => (x m.1,m.2))⟩
private def bridge : Run := ⟨s.startCut,s.endCut,s.level 1,[]⟩
private def late : Run :=
  ⟨s.endCut,x s.run.finish,s.level 2,
    (s.run.marks.filter (fun m => !s.earlyMark m)).map (fun m => (x m.1,m.2))⟩

private def new : List Run :=
  s.before.map lift ++ s.early :: s.bridge :: s.late :: s.after.map lift

private def Interior : Prop := s.run.left ≤ s.cut ∧ s.cut < s.run.right

private theorem old_mem : s.run ∈ s.old := by simp [old]

private theorem member {r : Run} (mem : r ∈ s.new) :
    (∃ p ∈ s.before ++ s.after, lift p = r) ∨ r = s.early ∨ r = s.bridge ∨ r = s.late := by
  simp only [new, List.mem_append, List.mem_map, List.mem_cons] at mem
  rcases mem with ⟨p,hp,eq⟩ | rfl | rfl | rfl | ⟨p,hp,eq⟩
  · exact Or.inl ⟨p,List.mem_append_left _ hp,eq⟩
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr rfl))
  · exact Or.inl ⟨p,List.mem_append_right _ hp,eq⟩

private theorem lift_mem {r : Run} (mem : r ∈ s.before ++ s.after) : lift r ∈ s.new := by
  rcases List.mem_append.mp mem with before | after
  · exact List.mem_append_left _ (List.mem_map_of_mem before)
  · exact List.mem_append_right _ (.tail _ (.tail _ (.tail _ (List.mem_map_of_mem after))))

private theorem early_mem : s.early ∈ s.new := by simp [new]
private theorem bridge_mem : s.bridge ∈ s.new := by simp [new]
private theorem late_mem : s.late ∈ s.new := by simp [new]

private theorem spans (inside : s.Interior) :
    (if s.run.forward then
      s.early.left = x s.run.left ∧ s.early.right = upper s.cut ∧
      s.late.left = lower s.cut ∧ s.late.right = x s.run.right
    else
      s.late.left = x s.run.left ∧ s.late.right = upper s.cut ∧
      s.early.left = lower s.cut ∧ s.early.right = x s.run.right) ∧
      s.bridge.left = lower s.cut ∧ s.bridge.right = upper s.cut := by
  simp only [Interior, Run.left, Run.right] at inside
  cases dir : s.run.forward
  · have down : s.run.finish ≤ s.run.start := by simpa [Run.forward] using dir
    simp only [Nat.min_eq_right down, Nat.max_eq_left down] at inside
    obtain ⟨lo, hi⟩ := inside
    simp [early, late, bridge, startCut, endCut, dir, Run.left, Run.right, x, lower, upper,
      Nat.min_eq_right down, Nat.max_eq_left down, min_def, max_def]
    omega
  · have up : s.run.start < s.run.finish := by simpa [Run.forward] using dir
    simp only [Nat.min_eq_left up.le, Nat.max_eq_right up.le] at inside
    obtain ⟨lo, hi⟩ := inside
    simp [early, late, bridge, startCut, endCut, dir, Run.left, Run.right, x, lower, upper,
      Nat.min_eq_left up.le, Nat.max_eq_right up.le, min_def, max_def]
    omega

private theorem directions (inside : s.Interior) :
    s.early.forward = s.run.forward ∧ s.bridge.forward = !s.run.forward ∧ s.late.forward = s.run.forward := by
  simp only [Interior, Run.left, Run.right] at inside
  cases dir : s.run.forward
  · have down : s.run.finish ≤ s.run.start := by simpa [Run.forward] using dir
    simp only [Nat.min_eq_right down, Nat.max_eq_left down] at inside
    simp [early, late, bridge, startCut, endCut, Run.forward, x, lower, upper, down.not_gt]
    omega
  · have up : s.run.start < s.run.finish := by simpa [Run.forward] using dir
    simp only [Nat.min_eq_left up.le, Nat.max_eq_right up.le] at inside
    simp [early, late, bridge, startCut, endCut, Run.forward, x, lower, upper, up]
    omega

private theorem lifts (r : Run) :
    (lift r).left = x r.left ∧ (lift r).right = x r.right ∧
    (lift r).forward = r.forward := by
  simp [lift, Run.reindex, Run.left, Run.right, Run.forward, x, min_def, max_def]

private theorem levels_bounded (k : Nat) (small : k ≤ 2) :
    3*s.run.height ≤ s.level k ∧ s.level k < 3*(s.run.height+1) + 2 := by
  unfold level y
  split_ifs <;> omega

private theorem level_order {k : Nat} (small : k ≤ 2) (r : Run) (diff : r.height ≠ s.run.height) :
    (s.level k < (lift r).height ↔ s.run.height < r.height) ∧
    ((lift r).height < s.level k ↔ r.height < s.run.height) := by
  have bound := s.levels_bounded k small
  change (s.level k < y r.height ↔ _) ∧ (y r.height < s.level k ↔ _)
  unfold y
  omega

private theorem covers_lift (r : Run) (t : Nat) :
    (lift r).covers (x t) = r.covers t := by
  obtain ⟨l,r',_⟩ := lifts r
  apply Bool.eq_iff_iff.mpr
  simp only [Run.covers, l, r', Bool.and_eq_true, decide_eq_true_eq, x]
  omega

private theorem spans_at_unit (s : TurnPairInsertion) (inside : s.Interior) (t : Nat) :
    s.bridge.covers (x t) = false ∧
    (s.early.covers (x t) = true ↔ s.run.covers t = true ∧
      (if s.run.forward then t ≤ s.cut else s.cut < t)) ∧
    (s.late.covers (x t) = true ↔ s.run.covers t = true ∧
      (if s.run.forward then s.cut < t else t ≤ s.cut)) := by
  obtain ⟨spans,bl,br⟩ := s.spans inside
  simp only [Run.covers, bl, br, Bool.and_eq_true, decide_eq_true_eq, Bool.and_eq_false_imp]
  have lo := inside.1
  have hi := inside.2
  cases dir : s.run.forward <;>
    simp only [dir, Bool.false_eq_true, ↓reduceIte] at spans ⊢ <;>
    obtain ⟨a,b,c,d⟩ := spans <;> simp only [a,b,c,d,x,lower,upper] <;>
    exact ⟨fun h => decide_eq_false (by omega), by omega, by omega⟩

private theorem other_mem {r : Run} (h : r ∈ s.before ++ s.after) : r ∈ s.old := by
  simp only [old, List.mem_append, List.mem_cons] at *
  exact h.elim Or.inl (fun tail => Or.inr (Or.inr tail))

private theorem other_height {r : Run} (checked : check s.old = true) (mem : r ∈ s.before ++ s.after) :
    r.height ≠ s.run.height := by
  have heights := heights_nodup_of_check checked
  simp only [old, List.map_append, List.map_cons, List.nodup_append', List.nodup_cons,
    List.disjoint_cons_right] at heights
  intro same
  rcases List.mem_append.mp mem with left | right
  · exact heights.2.2.1 (same ▸ List.mem_map_of_mem (f := Run.height) left)
  · exact heights.2.1.1 (same ▸ List.mem_map_of_mem (f := Run.height) right)

private inductive Source : Run → Run → Prop where
  | lifted {r} : r ∈ s.before ++ s.after → Source r (lift r)
  | early : Source s.run s.early
  | bridge : Source s.run s.bridge
  | late : Source s.run s.late

private theorem Source.old_mem {s : TurnPairInsertion} {p r : Run} (rel : s.Source p r) : p ∈ s.old := by
  cases rel with
  | lifted hm => exact s.other_mem hm
  | early | bridge | late => exact s.old_mem

private theorem Source.new_mem {s : TurnPairInsertion} {p r : Run} (rel : s.Source p r) : r ∈ s.new := by
  cases rel with
  | lifted hm => exact s.lift_mem hm
  | early => exact s.early_mem
  | bridge => exact s.bridge_mem
  | late => exact s.late_mem

private theorem hasSource {r : Run} (mem : r ∈ s.new) : ∃ p, s.Source p r := by
  rcases s.member mem with ⟨p, hm, rfl⟩ | rfl | rfl | rfl
  · exact ⟨p,.lifted hm⟩
  · exact ⟨s.run,.early⟩
  · exact ⟨s.run,.bridge⟩
  · exact ⟨s.run,.late⟩

private theorem Source.lower {s : TurnPairInsertion} {p q r t : Run} (fromP : s.Source p r) (fromQ : s.Source q t)
    (different : p.height ≠ q.height) :
    r.height < t.height ↔ p.height < q.height := by
  cases fromP <;> cases fromQ
  all_goals
    first
    | exact (s.level_order (k := 0) (by decide) _ different.symm).1
    | exact (s.level_order (k := 0) (by decide) _ different).2
    | exact (s.level_order (k := 1) (by decide) _ different.symm).1
    | exact (s.level_order (k := 1) (by decide) _ different).2
    | exact (s.level_order (k := 2) (by decide) _ different.symm).1
    | exact (s.level_order (k := 2) (by decide) _ different).2
    | exact (different rfl).elim
    | change y _ < y _ ↔ _
      unfold y
      omega

private theorem Source.covers_old {s : TurnPairInsertion} {p r : Run} (rel : s.Source p r) (inside : s.Interior)
    {t : Nat} (covers : r.covers (x t) = true) : p.covers t = true := by
  have ⟨mid,left,right⟩ := s.spans_at_unit inside t
  cases rel with
  | lifted => rwa [covers_lift] at covers
  | early => exact (left.mp covers).1
  | bridge => rw [mid] at covers; contradiction
  | late => exact (right.mp covers).1

private theorem covering_source {p : Run} (mem : p ∈ s.old) (inside : s.Interior)
    {t : Nat} (covers : p.covers t = true) : ∃ r, s.Source p r ∧ r.covers (x t) = true := by
  simp only [old, List.mem_append, List.mem_cons] at mem
  rcases mem with early | rfl | late
  · exact ⟨lift p,.lifted (List.mem_append_left _ early),(covers_lift p t).trans covers⟩
  · obtain ⟨_, left, right⟩ := s.spans_at_unit inside t
    cases dir : s.run.forward <;> by_cases fst : t ≤ s.cut
    · exact ⟨s.late,.late,right.mpr ⟨covers, by simpa [dir] using fst⟩⟩
    · exact ⟨s.early,.early,left.mpr ⟨covers, by simpa [dir] using Nat.lt_of_not_ge fst⟩⟩
    · exact ⟨s.early,.early,left.mpr ⟨covers, by simpa [dir] using fst⟩⟩
    · exact ⟨s.late,.late,right.mpr ⟨covers, by simpa [dir] using Nat.lt_of_not_ge fst⟩⟩
  · exact ⟨lift p,.lifted (List.mem_append_right _ late),(covers_lift p t).trans covers⟩

private theorem Source.readMark {s : TurnPairInsertion} {p r : Run} (rel : s.Source p r) (inside : s.Interior)
    {m : Mark} (cover : r.covers (x m.1) = true) :
    (x m.1,m.2) ∈ r.marks ↔ m ∈ p.marks := by
  have ⟨middle,earlySpan,lateSpan⟩ := s.spans_at_unit inside m.1
  have strict : Function.Injective (fun m : Mark => (x m.1,m.2)) := by
    rintro ⟨a,r⟩ ⟨b,t⟩ same
    simp only [Prod.mk.injEq] at same ⊢
    exact ⟨by have := same.1; dsimp [x] at this; omega,same.2⟩
  have listMap (ms : List Mark) : ((x m.1,m.2) ∈ ms.map (fun m => (x m.1,m.2))) ↔ m ∈ ms := by
    simp only [List.mem_map, strict.eq_iff, exists_eq_right]
  cases rel with
  | lifted => exact listMap _
  | bridge => rw [middle] at cover; contradiction
  | early =>
    rw [show s.early.marks = (s.run.marks.filter s.earlyMark).map (fun m => (x m.1,m.2)) from rfl,
      listMap, List.mem_filter]
    exact and_iff_left (by simpa [earlyMark] using (earlySpan.mp cover).2)
  | late =>
    rw [show s.late.marks = (s.run.marks.filter (fun m => !s.earlyMark m)).map (fun m => (x m.1,m.2)) from rfl,
      listMap, List.mem_filter]
    have range := (lateSpan.mp cover).2
    cases d : s.run.forward <;> exact and_iff_left (by simpa [earlyMark,d] using range)

private theorem old_height_injective (checked : check s.old = true) {p q : Run}
    (hp : p ∈ s.old) (hq : q ∈ s.old) (eq : p.height = q.height) : p = q := by
  have nodup := heights_nodup_of_check checked
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hp
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hq
  have same := (nodup.getElem_inj_iff
    (hi := by simpa using hi) (hj := by simpa using hj)).mp (by simpa using eq)
  cases same
  rfl

private theorem Source.same_at_point {s : TurnPairInsertion} {p r t : Run} (fromR : s.Source p r) (fromT : s.Source p t)
    (inside : s.Interior) (checked : check s.old = true) {a : Nat}
    (rCover : r.covers (x a) = true) (tCover : t.covers (x a) = true) : r = t := by
  have ⟨bridgeClear,earlySpan,lateSpan⟩ := s.spans_at_unit inside a
  cases fromR <;> cases fromT
  all_goals
    first
    | rfl
    | (exfalso; simp [bridgeClear] at rCover tCover)
    | (exfalso
       rename_i mem
       exact s.other_height checked mem rfl)
    | (exfalso
       have e := (earlySpan.mp (by assumption)).2
       have l := (lateSpan.mp (by assumption)).2
       cases d : s.run.forward <;> simp [d] at e l <;> omega)

private theorem Source.lower_at_point {s : TurnPairInsertion} {p q r t : Run} (fromR : s.Source p r) (fromT : s.Source q t)
    (inside : s.Interior) (checked : check s.old = true) {a : Nat}
    (rCover : r.covers (x a) = true) (tCover : t.covers (x a) = true) :
    r.height < t.height ↔ p.height < q.height := by
  by_cases different : p.height = q.height
  · obtain rfl := s.old_height_injective checked fromR.old_mem fromT.old_mem different
    obtain rfl := fromR.same_at_point fromT inside checked rCover tCover
    simp
  · exact fromR.lower fromT different

private theorem Source.mark_origin {s : TurnPairInsertion} {p r : Run} (rel : s.Source p r) (inside : s.Interior)
    (checked : check s.old = true) {m : Mark} (mem : m ∈ r.marks) :
    ∃ a ∈ p.marks, m = (x a.1,a.2) ∧ r.covers (x a.1) = true := by
  have getOld {q} (mem : q ∈ s.old) {m} (hm : m ∈ q.marks) : q.covers m.1 = true := by
    have geo := q.mark_inside (List.all_eq_true.mp (ordered_of_check checked) q mem) hm
    simp [Run.covers, geo.1.le, geo.2.le]
  have fromLeft := s.spans_at_unit inside
  have pMem := rel.old_mem
  cases rel with
  | lifted =>
    change m ∈ p.marks.map (fun m => (x m.1,m.2)) at mem
    obtain ⟨a, aMem, rfl⟩ := List.mem_map.mp mem
    exact ⟨a, aMem, rfl, (covers_lift _ _).trans (getOld pMem aMem)⟩
  | bridge => cases mem
  | early =>
    change m ∈ (s.run.marks.filter s.earlyMark).map (fun m => (x m.1,m.2)) at mem
    obtain ⟨a, aMem, rfl⟩ := List.mem_map.mp mem
    obtain ⟨marked, part⟩ := List.mem_filter.mp aMem
    exact ⟨a, marked, rfl, (fromLeft _).2.1.mpr ⟨getOld pMem marked, by simpa [earlyMark] using part⟩⟩
  | late =>
    change m ∈ (s.run.marks.filter (fun m => !s.earlyMark m)).map (fun m => (x m.1,m.2)) at mem
    obtain ⟨a, aMem, rfl⟩ := List.mem_map.mp mem
    obtain ⟨marked, part⟩ := List.mem_filter.mp aMem
    refine ⟨a, marked, rfl, (fromLeft _).2.2.mpr ⟨getOld pMem marked, ?_⟩⟩
    cases d : s.run.forward <;> simpa [earlyMark,d] using part

private theorem matched (inside : s.Interior) (checked : check s.old = true) :
    matchingRays s.new = true := by
  simp only [matchingRays, List.all_eq_true]
  intro r rm m hm t tm
  split
  · rename_i h
    obtain ⟨p, fromR⟩ := s.hasSource rm
    obtain ⟨q, fromT⟩ := s.hasSource tm
    obtain ⟨a, aMem, rfl, rCover⟩ := fromR.mark_origin inside checked hm
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    have lower := (fromT.lower_at_point fromR inside checked h.2 rCover).mp h.1
    have m := match_of_check checked fromR.old_mem fromT.old_mem aMem lower (fromT.covers_old inside h.2)
    exact List.contains_iff_mem.mpr ((fromT.readMark inside h.2).mpr m)
  · rfl

private def Before (dir : Bool) (a b : Nat) : Prop := if dir then a < b else b < a

private theorem ordered_of_marks (r : Run)
    (span : Before r.forward r.start r.finish)
    (marks : r.marks.Pairwise (fun a b => Before r.forward a.1 b.1))
    (bounds : ∀ m ∈ r.marks, Before r.forward r.start m.1 ∧ Before r.forward m.1 r.finish) :
    r.wellOrdered = true := by
  have points : r.points.Pairwise (Before r.forward) := by
    simp only [Run.points, List.cons_append, List.pairwise_cons, List.pairwise_append]
    refine ⟨?_, List.pairwise_map.mpr marks, by simp, ?_⟩
    · intro q mem
      rcases List.mem_append.mp mem with mark | finish
      · obtain ⟨m, marked, rfl⟩ := List.mem_map.mp mark
        exact (bounds m marked).1
      · obtain rfl := List.mem_singleton.mp finish
        exact span
    · intro p hp q hq
      obtain ⟨m, marked, rfl⟩ := List.mem_map.mp hp
      obtain rfl := List.mem_singleton.mp hq
      exact (bounds m marked).2
  apply List.all_eq_true.mpr
  intro pair adj
  have lt := rel_of_adjacent points adj
  cases h : r.forward <;> simpa [Run.wellOrdered, Before, h] using lt

private theorem ordered (inside : s.Interior) (checked : check s.old = true) :
    s.new.all Run.wellOrdered = true := by
  obtain ⟨firstDir, middleDir, lastDir⟩ := s.directions inside
  have old := List.all_eq_true.mp (ordered_of_check checked)
  have oldMarks := Run.marks_increasing s.run (old _ s.old_mem)
  have marks : s.run.marks.Pairwise (fun a b => Before s.run.forward a.1 b.1) := by
    cases d : s.run.forward <;> simpa [Run.marksLeftToRight, Before, d, List.pairwise_reverse] using oldMarks
  have subOrder {select : Mark → Bool} :
      ((s.run.marks.filter select).map (fun m => (x m.1,m.2))).Pairwise
        (fun a b => Before s.run.forward a.1 b.1) := by
    rw [List.pairwise_map]
    apply (marks.sublist List.filter_sublist).imp
    intro a b lt
    cases d : s.run.forward <;> simp [Before, d, x] at lt ⊢ <;> omega
  have eastSpan := inside.1
  have westSpan := inside.2
  apply List.all_eq_true.mpr
  intro r rm
  rcases s.member rm with ⟨p, pm, rfl⟩ | rfl | rfl | rfl
  · have coord : CoordinateOrder [p] x y :=
      ⟨fun _ _ => by unfold x; omega, fun _ _ => by unfold y; omega⟩
    exact (coord.wellOrdered List.mem_cons_self).trans (old _ (s.other_mem pm))
  · apply ordered_of_marks s.early
    · rw [firstDir]
      cases d : s.run.forward <;>
        simp only [Before, early, startCut, d, Bool.false_eq_true, ↓reduceIte, x, upper, lower] <;>
        simp only [Run.left, Run.right, min_def, max_def] at eastSpan westSpan <;>
        (have order := d; simp only [Run.forward, decide_eq_true_eq, decide_eq_false_iff_not] at order; split_ifs at eastSpan westSpan <;> omega)
    · rw [firstDir]
      exact subOrder
    · intro m mm
      change m ∈ (s.run.marks.filter s.earlyMark).map (fun m => (x m.1,m.2)) at mm
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp mm
      obtain ⟨mark, part⟩ := List.mem_filter.mp ha
      have span := s.run.mark_inside (old _ s.old_mem) mark
      rw [firstDir]
      cases d : s.run.forward <;>
        simp only [Before, early, startCut, d, Bool.false_eq_true, ↓reduceIte, x, upper, lower] <;>
        simp only [Run.left, Run.right, min_def, max_def] at span <;>
        simp only [earlyMark, d, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at part <;>
        (have order := d; simp only [Run.forward, decide_eq_true_eq, decide_eq_false_iff_not] at order;
         split_ifs at span <;> omega)
  · rw [Run.wellOrdered, middleDir]
    cases d : s.run.forward <;> simp [bridge, startCut, endCut, Run.points, d, lower, upper]
  · apply ordered_of_marks s.late
    · rw [lastDir]
      cases d : s.run.forward <;>
        simp only [Before, late, endCut, d, Bool.false_eq_true, ↓reduceIte, x, upper, lower] <;>
        simp only [Run.left, Run.right, min_def, max_def] at eastSpan westSpan <;>
        (have order := d; simp only [Run.forward, decide_eq_true_eq, decide_eq_false_iff_not] at order; split_ifs at eastSpan westSpan <;> omega)
    · rw [lastDir]
      exact subOrder
    · intro m mm
      change m ∈ (s.run.marks.filter (fun m => !s.earlyMark m)).map (fun m => (x m.1,m.2)) at mm
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp mm
      obtain ⟨mark, part⟩ := List.mem_filter.mp ha
      have span := s.run.mark_inside (old _ s.old_mem) mark
      rw [lastDir]
      cases d : s.run.forward <;>
        simp only [Before, late, endCut, d, Bool.false_eq_true, ↓reduceIte, x, upper, lower] <;>
        simp only [Run.left, Run.right, min_def, max_def] at span <;>
        simp only [earlyMark, d, Bool.false_eq_true, ↓reduceIte, Bool.not_eq_true',
          decide_eq_false_iff_not] at part <;>
        (have order := d; simp only [Run.forward, decide_eq_true_eq, decide_eq_false_iff_not] at order;
         split_ifs at span <;> omega)

private theorem heights (checked : check s.old = true) : (s.new.map Run.height).Nodup := by
  have strict : Function.Injective y := by intro a b eq; unfold y at eq; omega
  have oldNodup : ((s.old.map Run.height).map y).Nodup := (heights_nodup_of_check checked).map strict
  have different (v : Nat) (a : Nat) (step : a=1 ∨ a=2) : y v ≠ s.level a := by
    unfold level y
    rcases step with rfl | rfl <;> split_ifs <;> omega
  have perm : (s.new.map Run.height).Perm
      ((s.old.map Run.height).map y ++ [s.level 1,s.level 2]) := by
    unfold new old
    simp only [List.map_append, List.map_cons, List.map_map]
    change List.Perm (_ ++ s.level 0 :: s.level 1 :: s.level 2 :: _) (_ ++ _)
    have h0 : s.level 0 = y s.run.height := by simp [level]
    rw [h0]
    simp only [List.append_assoc]
    apply List.Perm.append_left
    apply List.Perm.cons
    exact List.perm_append_comm (l₁ := [s.level 1,s.level 2])
  apply perm.nodup_iff.mpr
  refine List.nodup_append.mpr ⟨oldNodup, ?_, ?_⟩
  · have ne : s.level 1 ≠ s.level 2 := by unfold level y; split_ifs <;> omega
    simp [ne]
  · intro a ha b hb eq
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl
    · exact different _ _ (Or.inl rfl) eq
    · exact different _ _ (Or.inr rfl) eq

private def adjacent {α : Type*} (l : List α) : List (α × α) := l.zip l.tail

private theorem adjacent_append {α : Type*} (pre post : List α) (a b : α) :
    adjacent (pre ++ a :: b :: post) = adjacent (pre ++ [a]) ++ (a,b) :: adjacent (b :: post) := by
  induction pre with
  | nil => rfl
  | cons p pre ih => cases pre <;> simp_all [adjacent]

private theorem adjacent_map {α β : Type*} (f : α → β) (l : List α) :
    adjacent (l.map f) = (adjacent l).map (Prod.map f f) := by
  simp [adjacent, ← List.map_tail, List.zip_map]

private theorem before_last {α : Type*} {xs : List α} {a b c : α}
    (mem : (b,c) ∈ adjacent (xs ++ [a])) : b ∈ xs := by
  induction xs with
  | nil => simp [adjacent] at mem
  | cons d xs ih =>
    cases xs <;> simp_all [adjacent]
    exact mem.elim (fun h => Or.inl h.1) (fun h => Or.inr (ih h))

private theorem after_first {α : Type*} {xs : List α} {a b c : α}
    (mem : (b,c) ∈ adjacent (a :: xs)) : c ∈ xs :=
  (List.of_mem_zip mem).2

private theorem inherited_joins {p q r t : Run} (inside : s.Interior) (checked : check s.old = true)
    (fromR : s.Source p r) (fromT : s.Source q t)
    (original : (p,q) ∈ adjacent s.old)
    (ends : r.finish = x p.finish ∧ t.start = x q.start)
    (directions : r.forward = p.forward ∧ t.forward = q.forward) : joins s.new r t = true := by
  have join := joins_of_check checked original
  simp only [joins, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, List.all_eq_true,
    Bool.not_eq_true_eq_eq_false, Bool.and_eq_false_imp, decide_eq_true_eq] at join ⊢
  refine ⟨⟨by rw [ends.1,ends.2,join.1.1], by simpa only [directions.1,directions.2] using join.1.2⟩, ?_⟩
  intro b bm heights
  rw [ends.1]
  rw [Bool.eq_false_iff]
  intro cover
  obtain ⟨a, fromB⟩ := s.hasSource bm
  have rCover : r.covers (x p.finish) = true := by
    rw [← ends.1]
    simp [Run.covers, Run.left, Run.right]
  have tCover : t.covers (x p.finish) = true := by
    rw [join.1.1, ← ends.2]
    simp [Run.covers, Run.left, Run.right]
  have left := (fromR.lower_at_point fromB inside checked rCover cover)
  have right := (fromT.lower_at_point fromB inside checked tCover cover)
  have left' := (fromB.lower_at_point fromR inside checked cover rCover)
  have right' := (fromB.lower_at_point fromT inside checked cover tCover)
  have between : min p.height q.height < a.height ∧ a.height < max p.height q.height := by
    simpa only [min_lt_iff, lt_max_iff, left, right, left', right'] using heights
  have oldClear := join.2 a fromB.old_mem between
  rw [fromB.covers_old inside cover] at oldClear
  contradiction

private theorem new_connectors (inside : s.Interior) (checked : check s.old = true) :
    ∀ r t, (r,t) ∈ adjacent s.new → joins s.new r t = true := by
  intro r t mem
  have ⟨dEarly,dBridge,dLate⟩ := s.directions inside
  have preMap : s.before.map lift ++ [s.early] = (s.before ++ [s.run]).map
      (fun r => if r = s.run then s.early else lift r) := by
    simp only [List.map_append, List.map_cons, List.map_nil, ite_true]
    congr 1
    apply List.map_congr_left
    intro p hp
    have ne := s.other_height checked (List.mem_append_left _ hp)
    simp only [show p ≠ s.run from fun eq => ne (congrArg Run.height eq), ite_false]
  have postMap : s.late :: s.after.map lift = (s.run :: s.after).map
      (fun r => if r = s.run then s.late else lift r) := by
    simp only [List.map_cons, ite_true]
    congr 1
    apply List.map_congr_left
    intro p hp
    have ne := s.other_height checked (List.mem_append_right _ hp)
    simp only [show p ≠ s.run from fun eq => ne (congrArg Run.height eq), ite_false]
  have split : adjacent s.new = adjacent (s.before.map lift ++ [s.early]) ++
      (s.early,s.bridge) :: (s.bridge,s.late) :: adjacent (s.late :: s.after.map lift) := by
    rw [new, adjacent_append]
    rfl
  simp only [split, List.mem_append, List.mem_cons] at mem
  rcases mem with pre | eq | eq | post
  · rw [preMap, adjacent_map] at pre
    obtain ⟨⟨p,q⟩, mem, eq⟩ := List.mem_map.mp pre
    have pm := before_last mem
    have pne := s.other_height checked (List.mem_append_left s.after pm)
    simp only [Prod.map, show p ≠ s.run from fun eq => pne (congrArg Run.height eq), ite_false] at eq
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    have oldMem : (p,q) ∈ adjacent s.old := by
      cases sAfter : s.after with
      | nil => simpa [old,sAfter] using mem
      | cons a tail => rw [old,sAfter,adjacent_append]; exact List.mem_append_left _ mem
    by_cases last : q = s.run
    · subst q
      simpa only [ite_true] using
        s.inherited_joins inside checked (.lifted (List.mem_append_left _ pm)) .early oldMem
          ⟨rfl,rfl⟩ ⟨(lifts p).2.2,dEarly⟩
    · have qm : q ∈ s.before := (List.mem_append.mp (List.mem_of_mem_tail (List.of_mem_zip mem).2)).resolve_right
        (fun one => last (List.mem_singleton.mp one))
      simpa only [last, ite_false] using
        s.inherited_joins inside checked (.lifted (List.mem_append_left _ pm))
          (.lifted (List.mem_append_left _ qm)) oldMem ⟨rfl,rfl⟩ ⟨(lifts p).2.2,(lifts q).2.2⟩
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    unfold joins
    rw [show s.early.finish = s.bridge.start from rfl,dEarly,dBridge]
    have gap (v : Nat) : ¬ (min s.early.height s.bridge.height < v ∧ v < max s.early.height s.bridge.height) := by
      cases h : s.east <;> simp only [level, early, bridge, h, Bool.false_eq_true, ite_false, ite_true,
        min_def,max_def,y] <;> split_ifs <;> omega
    have clear : (s.new.all fun c => !(decide (min s.early.height s.bridge.height < c.height ∧
          c.height < max s.early.height s.bridge.height) && c.covers s.bridge.start)) = true := by
      apply List.all_eq_true.mpr
      intro c _
      rw [decide_eq_false (gap c.height)]
      rfl
    rw [clear]
    cases d : s.run.forward <;> simp
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    unfold joins
    rw [show s.bridge.finish = s.late.start from rfl,dBridge,dLate]
    have gap (v : Nat) : ¬ (min s.bridge.height s.late.height < v ∧ v < max s.bridge.height s.late.height) := by
      cases h : s.east <;> simp only [level, bridge, late, h, Bool.false_eq_true, ite_false, ite_true,
        min_def,max_def,y] <;> split_ifs <;> omega
    have clear : (s.new.all fun c => !(decide (min s.bridge.height s.late.height < c.height ∧
          c.height < max s.bridge.height s.late.height) && c.covers s.late.start)) = true := by
      apply List.all_eq_true.mpr
      intro c _
      rw [decide_eq_false (gap c.height)]
      rfl
    rw [clear]
    cases d : s.run.forward <;> simp
  · rw [postMap, adjacent_map] at post
    obtain ⟨⟨p,q⟩, mem, eq⟩ := List.mem_map.mp post
    have qm := after_first mem
    have qne := s.other_height checked (List.mem_append_right s.before qm)
    simp only [Prod.map, show q ≠ s.run from fun eq => qne (congrArg Run.height eq), ite_false] at eq
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    have oldMem : (p,q) ∈ adjacent s.old := by
      cases sAfter : s.after with
      | nil => simp [sAfter] at qm
      | cons a tail =>
        rw [sAfter, adjacent] at mem
        simp only [List.tail_cons, List.zip_cons_cons, List.mem_cons] at mem
        rw [old,sAfter,adjacent_append]
        exact mem.elim (fun eq => List.mem_append_right _ (by rw [eq]; exact List.mem_cons_self))
          (fun rest => List.mem_append_right _ (List.mem_cons_of_mem _ rest))
    by_cases first : p = s.run
    · subst p
      simpa only [ite_true] using
        s.inherited_joins inside checked .late (.lifted (List.mem_append_right _ qm)) oldMem
          ⟨rfl,rfl⟩ ⟨dLate,(lifts q).2.2⟩
    · have pm : p ∈ s.after := (List.mem_cons.mp (List.of_mem_zip mem).1).resolve_left first
      simpa only [first, ite_false] using
        s.inherited_joins inside checked (.lifted (List.mem_append_right _ pm))
          (.lifted (List.mem_append_right _ qm)) oldMem ⟨rfl,rfl⟩ ⟨(lifts p).2.2,(lifts q).2.2⟩

private theorem station_perm :
    (stationAbscissas s.new).Perm ((stationAbscissas s.old).map x ++ [s.startCut,s.endCut]) := by
  have tail : (s.new.map Run.finish).Perm ((s.old.map Run.finish).map x ++ [s.startCut,s.endCut]) := by
    unfold new old
    simp only [List.map_append,List.map_cons,List.map_map]
    change List.Perm (_ ++ s.startCut :: s.endCut :: x s.run.finish :: _) (_ ++ _)
    simp only [List.append_assoc]
    apply List.Perm.append_left
    exact List.perm_append_comm (l₁ := [s.startCut,s.endCut])
  have same : (s.new.head?.map Run.start).toList = (s.old.head?.map Run.start).toList.map x := by
    cases oldPre : s.before <;> simp [new,old,oldPre,lift,Run.reindex,early]
  unfold stationAbscissas
  rw [same, List.map_append, List.append_assoc]
  exact tail.append_left _

private theorem fresh_station (a : Nat) : x a ≠ s.startCut ∧ x a ≠ s.endCut := by
  unfold startCut endCut
  cases d : s.run.forward <;> simp [x, upper, lower] <;> omega

private theorem connections (inside : s.Interior) (checked : check s.old = true) : RunConnections s.new := by
  have old := RunConnections.of_check checked
  refine ⟨s.station_perm.nodup_iff.mpr ?_, s.new_connectors inside checked, ?_⟩
  · have strict : Function.Injective x := by intro a b h; unfold x at h; omega
    have ne : s.startCut ≠ s.endCut := by
      cases d : s.run.forward <;> simp [startCut,endCut,d,upper,lower]
    refine List.nodup_append.mpr ⟨old.stations.map strict, by simp [ne], ?_⟩
    intro a ha b hb eq
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp ha
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    exact hb.elim (fun h => (s.fresh_station t).1 (h ▸ eq)) (fun h => (s.fresh_station t).2 (h ▸ eq))
  · intro r rm m hm lies
    obtain ⟨p, orig⟩ := s.hasSource rm
    obtain ⟨a, am, rfl, _⟩ := orig.mark_origin inside checked hm
    have among := s.station_perm.mem_iff.mp lies
    rcases List.mem_append.mp among with mapped | fresh
    · obtain ⟨t, before, eq⟩ := List.mem_map.mp mapped
      have same : t = a.1 := by change x t = x a.1 at eq; unfold x at eq; omega
      exact old.marks p orig.old_mem a am (same ▸ before)
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at fresh
      exact fresh.elim (s.fresh_station a.1).1 (s.fresh_station a.1).2

private theorem heading (inside : s.Interior) (checked : check s.old = true) :
    (s.new.head?.map Run.forward).getD false = true := by
  have dir : (s.old.head?.map Run.forward).getD false = true := by
    have center := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp checked).1).1
    simp only [simpleCenterline, Bool.and_eq_true] at center
    exact center.1.1.1.1.1.2
  cases oldPre : s.before with
  | nil => simpa only [new, old, oldPre, List.map_nil, List.nil_append, List.head?_cons, Option.map_some,
      Option.getD_some, (s.directions inside).1] using dir
  | cons r rs =>
    simpa only [new,old,oldPre,List.map_cons,List.cons_append,List.head?_cons,Option.map_some,
      Option.getD_some,(lifts r).2.2] using dir

private def Unit (r : Run) (t : Nat) : Prop := r.left ≤ t ∧ t < r.right

private theorem probe_spans (inside : s.Interior) (t : Nat) :
    ¬ Unit s.bridge (probe t) ∧
    (Unit s.early (probe t) ↔ Unit s.run t ∧ (if s.run.forward then t < s.cut else s.cut ≤ t)) ∧
    (Unit s.late (probe t) ↔ Unit s.run t ∧ (if s.run.forward then s.cut ≤ t else t < s.cut)) := by
  obtain ⟨spans,bl,br⟩ := s.spans inside
  have lo := inside.1
  have hi := inside.2
  cases d : s.run.forward <;> simp only [d, Bool.false_eq_true, ↓reduceIte] at spans ⊢ <;>
    obtain ⟨a,b,c,d⟩ := spans <;> simp only [Unit,a,b,c,d,bl,br,x,lower,upper,probe] <;> omega

private theorem Source.unit_old {s : TurnPairInsertion} {p r : Run} (rel : s.Source p r)
    (inside : s.Interior) {a : Nat} (covers : Unit r (probe a)) : Unit p a := by
  have ⟨bridgeClear,earlySpan,lateSpan⟩ := s.probe_spans inside a
  cases rel with
  | lifted =>
    have ⟨lo,hi,_⟩ := lifts p
    simp only [Unit,lo,hi,probe,x] at covers
    exact ⟨by omega,by omega⟩
  | early => exact (earlySpan.mp covers).1
  | bridge => exact (bridgeClear covers).elim
  | late => exact (lateSpan.mp covers).1

private theorem Source.same_at_probe {s : TurnPairInsertion} {p r t : Run} (fromR : s.Source p r) (fromT : s.Source p t)
    (inside : s.Interior) (checked : check s.old = true) {a : Nat}
    (rCover : Unit r (probe a)) (tCover : Unit t (probe a)) : r = t := by
  have ⟨bridgeClear,earlySpan,lateSpan⟩ := s.probe_spans inside a
  cases fromR <;> cases fromT
  all_goals
    first
    | rfl
    | exact (bridgeClear (by assumption)).elim
    | (exfalso
       rename_i mem
       exact s.other_height checked mem rfl)
    | (exfalso
       have e := (earlySpan.mp (by assumption)).2
       have l := (lateSpan.mp (by assumption)).2
       cases d : s.run.forward <;> simp [d] at e l <;> omega)

private theorem constrained_inherits (inside : s.Interior) (checked : check s.old = true)
    {r p : Run} (rel : s.Source p r)
    {a b i j : Nat} (seg : (i,j) ∈ r.segments)
    (probeIn : ∀ t, a ≤ t → t < b → i ≤ probe t ∧ probe t < j)
    (covered : constrained s.new r i j = true) : constrained s.old p a b = true := by
  apply (constrained_iff _ _ _ _).mpr
  intro t lo hi
  have atProbe := probeIn t lo hi
  obtain ⟨c, cm, below, lc, hc⟩ := (constrained_iff _ _ _ _).mp covered _ atProbe.1 atProbe.2
  obtain ⟨q, fromC⟩ := s.hasSource cm
  have cCover : Unit c (probe t) := ⟨lc,hc⟩
  have rOrd := List.all_eq_true.mp (s.ordered inside checked) r rel.new_mem
  obtain ⟨ia,ja⟩ := Run.segment_endpoints_mem seg
  have rCover : Unit r (probe t) :=
    ⟨((r.point_between_edges rOrd ia).1.trans atProbe.1),atProbe.2.trans_le (r.point_between_edges rOrd ja).2⟩
  have diff : q.height ≠ p.height := by
    intro same
    obtain rfl := s.old_height_injective checked fromC.old_mem rel.old_mem same
    obtain rfl := fromC.same_at_probe rel inside checked cCover rCover
    exact (Nat.lt_irrefl _ below)
  exact ⟨q, fromC.old_mem, (fromC.lower rel diff).mp below, fromC.unit_old inside cCover⟩

private theorem Source.visible_at_point {s : TurnPairInsertion} {p q r t : Run}
    (fromR : s.Source p r) (fromT : s.Source q t)
    (inside : s.Interior) (checked : check s.old = true) {a : Nat}
    (rCover : r.covers (x a) = true) (tCover : t.covers (x a) = true) :
    visible s.new r t (x a) = visible s.old p q a := by
  have lower := fromR.lower_at_point fromT inside checked rCover tCover
  have upperCover := fromT.covers_old inside tCover
  apply Bool.eq_iff_iff.mpr
  simp only [visible, Bool.and_eq_true, decide_eq_true_eq, tCover, upperCover, and_true,
    Bool.not_eq_true', List.any_eq_false, lower]
  constructor
  · rintro ⟨lt, clear⟩
    refine ⟨lt, ?_⟩
    rintro b bm ⟨⟨l,u⟩,cover⟩
    obtain ⟨c, fromC, atX⟩ := s.covering_source bm inside cover
    exact clear c fromC.new_mem ⟨⟨
      (fromR.lower_at_point fromC inside checked rCover atX).mpr l,
      (fromC.lower_at_point fromT inside checked atX tCover).mpr u⟩, atX⟩
  · rintro ⟨lt, clear⟩
    refine ⟨lt, ?_⟩
    rintro c cm ⟨⟨l,u⟩,atX⟩
    obtain ⟨b, fromC⟩ := s.hasSource cm
    exact clear b fromC.old_mem ⟨⟨
      (fromR.lower_at_point fromC inside checked rCover atX).mp l,
      (fromC.lower_at_point fromT inside checked atX tCover).mp u⟩,
      fromC.covers_old inside atX⟩

private theorem balanceWhere_map (f : Mark → Bool) (ms : List Mark) :
    balanceWhere f (ms.map fun a => (x a.1,a.2)) = balanceWhere (fun a => f (x a.1,a.2)) ms := by
  simp [balanceWhere, List.filter_map, List.map_map, Function.comp_def]

private theorem balanceWhere_partition (f select : Mark → Bool) (ms : List Mark) :
    balanceWhere f (ms.filter select) + balanceWhere f (ms.filter fun a => !select a) =
      balanceWhere f ms := by
  induction ms with
  | nil => rfl
  | cons m ms ih =>
    cases pick : select m <;> cases count : f m <;>
      simp [balanceWhere, pick,count,balance] at ih ⊢ <;> omega

private theorem visibleBalance_inherits (inside : s.Interior) (checked : check s.old = true)
    {t q : Run} (upperSource : s.Source q t) {i j a b : Nat}
    (seg : (i,j) ∈ t.segments)
    (markersIn : ∀ k, (i < x k ∧ x k < j) ↔ (a < k ∧ k < b)) :
    visibleBalance s.new t i j = visibleBalance s.old q a b := by
  let pred (r : Run) (m : Mark) := i < m.1 && m.1 < j && visible s.new r t m.1
  let oldPred (p : Run) (m : Mark) := a < m.1 && m.1 < b && visible s.old p q m.1
  let part (r : Run) := balanceWhere (pred r) r.marks
  let oldPart (p : Run) := balanceWhere (oldPred p) p.marks
  have oldCover {p : Run} (pm : p ∈ s.old) {m : Mark} (mm : m ∈ p.marks) : p.covers m.1 = true := by
    have h := p.mark_inside (List.all_eq_true.mp (ordered_of_check checked) p pm) mm
    simp [Run.covers,h.1.le,h.2.le]
  have same {r p : Run} (orig : s.Source p r) (m : Mark) (covers : r.covers (x m.1) = true) :
      pred r (x m.1,m.2) = oldPred p m := by
    apply Bool.eq_iff_iff.mpr
    simp only [pred,oldPred,Bool.and_eq_true,decide_eq_true_eq,markersIn]
    by_cases span : a < m.1 ∧ m.1 < b
    · have ends := Run.segment_endpoints_mem seg
      have well := List.all_eq_true.mp (s.ordered inside checked) t upperSource.new_mem
      have atX := (markersIn m.1).mpr span
      have upper : t.covers (x m.1) = true := by
        simp [Run.covers, (t.point_between_edges well ends.1).1.trans atX.1.le,
          atX.2.le.trans (t.point_between_edges well ends.2).2]
      rw [orig.visible_at_point upperSource inside checked covers upper]
    · simp [span]
  have lifted (p : Run) (pm : p ∈ s.before ++ s.after) : part (lift p) = oldPart p := by
    change balanceWhere (pred (lift p)) (p.marks.map (fun a => (x a.1,a.2))) = _
    rw [balanceWhere_map]
    unfold balanceWhere oldPart
    congr 2
    apply List.filter_congr
    intro m mm
    exact same (.lifted pm) m ((covers_lift p m.1).trans (oldCover (s.other_mem pm) mm))
  have forEarly : part s.early = balanceWhere (oldPred s.run) (s.run.marks.filter s.earlyMark) := by
    change balanceWhere (pred s.early) ((s.run.marks.filter s.earlyMark).map
      (fun a => (x a.1,a.2))) = _
    rw [balanceWhere_map]
    unfold balanceWhere
    congr 2
    apply List.filter_congr
    intro m mm
    have ⟨mark, select⟩ := List.mem_filter.mp mm
    apply same .early
    exact (s.spans_at_unit inside m.1).2.1.mpr
      ⟨oldCover s.old_mem mark, by simpa [earlyMark] using select⟩
  have forLate : part s.late = balanceWhere (oldPred s.run) (s.run.marks.filter fun m => !s.earlyMark m) := by
    change balanceWhere (pred s.late) ((s.run.marks.filter (fun m => !s.earlyMark m)).map
      (fun a => (x a.1,a.2))) = _
    rw [balanceWhere_map]
    unfold balanceWhere
    congr 2
    apply List.filter_congr
    intro m mm
    have ⟨mark, select⟩ := List.mem_filter.mp mm
    apply same .late
    refine (s.spans_at_unit inside m.1).2.2.mpr ⟨oldCover s.old_mem mark, ?_⟩
    cases d : s.run.forward <;> simpa [earlyMark,d] using select
  have tiny : part s.bridge = 0 := rfl
  have before : (s.before.map (part ∘ lift)) = s.before.map oldPart :=
    List.map_congr_left fun p hp => lifted _ (List.mem_append_left _ hp)
  have after : (s.after.map (part ∘ lift)) = s.after.map oldPart :=
    List.map_congr_left fun p hp => lifted _ (List.mem_append_right _ hp)
  change (s.new.map part).sum = (s.old.map oldPart).sum
  simp only [new,old,List.map_append,List.map_cons,List.map_map,before,after,List.sum_append,
    List.sum_cons,tiny, Int.zero_add,forEarly,forLate]
  have partition := balanceWhere_partition (oldPred s.run) s.earlyMark s.run.marks
  change _ = _ + (balanceWhere (oldPred s.run) s.run.marks + _)
  omega

private theorem empty_visibleBalance {t : Run} (inside : s.Interior) (checked : check s.old = true)
    {i j : Nat} (empty : ∀ k, ¬ (i < x k ∧ x k < j)) :
    visibleBalance s.new t i j = 0 := by
  unfold visibleBalance
  have vanishes (r : Run) (mem : r ∈ s.new) :
      balanceWhere (fun m => i < m.1 && m.1 < j && visible s.new r t m.1) r.marks = 0 := by
    obtain ⟨p, source⟩ := s.hasSource mem
    have noRay : (r.marks.filter fun m => i < m.1 && m.1 < j && visible s.new r t m.1) = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro m hm
      obtain ⟨oldMem, test⟩ := List.mem_filter.mp hm
      obtain ⟨k, _, rfl, _⟩ := source.mark_origin inside checked oldMem
      simp only [Bool.and_eq_true,decide_eq_true_eq] at test
      exact empty k.1 test.1
    simp [balanceWhere,noRay,balance]
  exact List.sum_eq_zero (fun _ h => by obtain ⟨r,mem,rfl⟩ := List.mem_map.mp h; exact vanishes r mem)

private def leftPiece : Run := if s.run.forward then s.early else s.late
private def rightPiece : Run := if s.run.forward then s.late else s.early

private theorem endpoint_sides (inside : s.Interior) :
    (if s.run.forward then s.run.start ≤ s.cut ∧ s.cut < s.run.finish
      else s.run.finish ≤ s.cut ∧ s.cut < s.run.start) := by
  have ⟨lo,hi⟩ := inside
  cases dir : s.run.forward
  · have le : s.run.finish ≤ s.run.start := by simpa [Run.forward] using dir
    simpa only [Bool.false_eq_true, ite_false, Run.left, Run.right, min_eq_right le,max_eq_left le] using And.intro lo hi
  · have lt : s.run.start < s.run.finish := by simpa [Run.forward] using dir
    simpa only [ite_true, Run.left, Run.right,min_eq_left lt.le,max_eq_right lt.le] using And.intro lo hi

private theorem left_points (inside : s.Interior) (z : Nat) :
    z ∈ s.leftPiece.points ↔ z = upper s.cut ∨ ∃ k ∈ s.run.points, k ≤ s.cut ∧ z = x k := by
  have sides := s.endpoint_sides inside
  cases d : s.run.forward <;> simp only [d,Bool.false_eq_true,ite_false,ite_true] at sides <;>
    simp only [leftPiece,early,late,Run.points,startCut,endCut,earlyMark,d,Bool.false_eq_true,↓reduceIte,
      List.mem_cons,List.mem_append,List.map_map,List.mem_map,List.mem_filter,
      Function.comp_apply,Bool.not_eq_true',decide_eq_false_iff_not,decide_eq_true_eq,
      exists_eq_left,or_and_right, exists_or] <;>
    (simp [sides.1, sides.2.not_ge]; aesop)

private theorem right_points (inside : s.Interior) (z : Nat) :
    z ∈ s.rightPiece.points ↔ z = lower s.cut ∨ ∃ k ∈ s.run.points, s.cut < k ∧ z = x k := by
  have sides := s.endpoint_sides inside
  cases d : s.run.forward <;> simp only [d,Bool.false_eq_true,ite_false,ite_true] at sides <;>
    simp only [rightPiece,early,late,Run.points,startCut,endCut,earlyMark,d,Bool.false_eq_true,↓reduceIte,
      List.mem_cons,List.mem_append,List.map_map,List.mem_map,List.mem_filter,
      Function.comp_apply,Bool.not_eq_true',decide_eq_false_iff_not,decide_eq_true_eq,
      exists_eq_left,or_and_right, exists_or] <;>
    (simp [sides.1.not_gt, sides.2]; aesop)

private theorem lift_points (r : Run) : (lift r).points = r.points.map x := by
  simp [lift,Run.reindex,Run.points,List.map_map,Function.comp_def]
  intros
  rfl

private def Inherits (i j : Nat) (r : Run) : Prop :=
  ∃ a b, (a,b) ∈ r.segments ∧
    (∀ k, (i < x k ∧ x k < j) ↔ (a < k ∧ k < b)) ∧
    (∀ k, a ≤ k → k < b → i ≤ probe k ∧ probe k < j)

private theorem inherits_of_points {r p : Run} {i j a b : Nat} (order : p.wellOrdered = true)
    (clear : ∀ k ∈ r.points, ¬ (i < k ∧ k < j))
    (aMem : a ∈ p.points) (bMem : b ∈ p.points) (ab : a < b)
    (points : ∀ k ∈ p.points, a < k → k < b → x k ∈ r.points)
    (insideOpen : ∀ k, (i < x k ∧ x k < j) ↔ (a < k ∧ k < b))
    (insideProbe : ∀ k, a ≤ k → k < b → i ≤ probe k ∧ probe k < j) : Inherits i j p :=
  ⟨a,b,Run.segment_of_points order aMem bMem ab
    (fun k hk both => clear (x k) (points k hk both.1 both.2) ((insideOpen k).mpr both)),insideOpen,insideProbe⟩

private theorem left_segment {i j : Nat} (inside : s.Interior)
    (atCut : s.cut ∈ s.run.points) (oldOrder : s.run.wellOrdered = true)
    (lt : i < j) (atI : i ∈ s.leftPiece.points) (atJ : j ∈ s.leftPiece.points)
    (clear : ∀ k ∈ s.leftPiece.points, ¬ (i < k ∧ k < j)) :
    (∀ k, ¬ (i < x k ∧ x k < j)) ∨ Inherits i j s.run := by
  obtain rfl | ⟨a, am, lo, rfl⟩ := (s.left_points inside i).mp atI
  · rcases (s.left_points inside j).mp atJ with rfl | ⟨b,bm,hi,rfl⟩ <;> simp only [upper,x] at lt <;> omega
  obtain rfl | ⟨b,bm,hi,rfl⟩ := (s.left_points inside j).mp atJ
  · have exactA : a = s.cut := by
      by_contra ne
      have point := (s.left_points inside (x s.cut)).mpr (Or.inr ⟨s.cut,atCut,le_rfl,rfl⟩)
      apply clear _ point
      simp only [upper,x]
      omega
    subst a
    exact Or.inl (fun k => by simp only [upper,x]; omega)
  · apply Or.inr
    refine inherits_of_points (r := s.leftPiece) oldOrder clear am bm (by unfold x at lt; omega) ?_ ?_ ?_
    · intro k km low high
      exact (s.left_points inside (x k)).mpr (Or.inr ⟨k,km,high.le.trans hi,rfl⟩)
    · intro k
      unfold x
      omega
    · intro k low high
      simp only [probe,x]
      omega

private theorem right_segment {i j : Nat} (inside : s.Interior)
    (atCut : s.cut ∈ s.run.points) (oldOrder : s.run.wellOrdered = true)
    (lt : i < j) (atI : i ∈ s.rightPiece.points) (atJ : j ∈ s.rightPiece.points)
    (clear : ∀ k ∈ s.rightPiece.points, ¬ (i < k ∧ k < j)) :
    Inherits i j s.run := by
  obtain rfl | ⟨b,bm,hi,rfl⟩ := (s.right_points inside j).mp atJ
  · rcases (s.right_points inside i).mp atI with rfl | ⟨a,am,lo,rfl⟩ <;> simp only [lower,x] at lt <;> omega
  obtain rfl | ⟨a,am,lo,rfl⟩ := (s.right_points inside i).mp atI
  · refine inherits_of_points (r := s.rightPiece) oldOrder clear atCut bm hi ?_ ?_ ?_
    · intro k km low _
      exact (s.right_points inside (x k)).mpr (Or.inr ⟨k,km,low,rfl⟩)
    · intro k
      simp only [lower,x]
      omega
    · intro k low high
      simp only [probe,lower,x]
      omega
  · refine inherits_of_points (r := s.rightPiece) oldOrder clear am bm (by unfold x at lt; omega) ?_ ?_ ?_
    · intro k km low _
      exact (s.right_points inside (x k)).mpr (Or.inr ⟨k,km,lo.trans low,rfl⟩)
    · intro k
      unfold x
      omega
    · intro k low high
      simp only [probe,x]
      omega

private theorem new_segment_class {r p : Run} (inside : s.Interior) (checked : check s.old = true)
    (atPoint : s.cut ∈ s.run.points) (source : s.Source p r)
    {i j : Nat} (seg : (i,j) ∈ r.segments) :
    (∀ k, ¬ (i < x k ∧ x k < j)) ∨ Inherits i j p := by
  have newOrd := List.all_eq_true.mp (s.ordered inside checked) r source.new_mem
  have oldOrd := List.all_eq_true.mp (ordered_of_check checked) p source.old_mem
  have ⟨atI,atJ⟩ := Run.segment_endpoints_mem seg
  have lt := r.segment_lt newOrd seg
  have clear (k : Nat) := r.no_point_inside_segment newOrd (x := k) seg
  rcases source with mem | _ | _ | _
  · rw [lift_points] at atI atJ
    obtain ⟨a,am,rfl⟩ := List.mem_map.mp atI
    obtain ⟨b,bm,rfl⟩ := List.mem_map.mp atJ
    refine Or.inr (inherits_of_points oldOrd clear am bm (by unfold x at lt; omega) (fun k km _ _ => ?_) ?_ ?_)
    · rw [lift_points]
      exact List.mem_map_of_mem km
    · intro k
      unfold x
      omega
    · intro k lo hi
      simp only [probe,x]
      omega
  · by_cases d : s.run.forward
    · have earlier : s.leftPiece = s.early := by simp [leftPiece,d]
      rw [← earlier] at atI atJ clear
      exact s.left_segment inside atPoint oldOrd lt atI atJ clear
    · have earlier : s.rightPiece = s.early := by simp [rightPiece,d]
      rw [← earlier] at atI atJ clear
      exact Or.inr (s.right_segment inside atPoint oldOrd lt atI atJ clear)
  · have ⟨_,l,u⟩ := s.spans inside
    have iLow := (s.bridge.point_between_edges newOrd atI).1
    have jHigh := (s.bridge.point_between_edges newOrd atJ).2
    rw [l] at iLow
    rw [u] at jHigh
    exact Or.inl (fun k => by simp only [lower,upper,x] at iLow jHigh ⊢; omega)
  · by_cases d : s.run.forward
    · have later : s.rightPiece = s.late := by simp [rightPiece,d]
      rw [← later] at atI atJ clear
      exact Or.inr (s.right_segment inside atPoint oldOrd lt atI atJ clear)
    · have later : s.leftPiece = s.late := by simp [leftPiece,d]
      rw [← later] at atI atJ clear
      exact s.left_segment inside atPoint oldOrd lt atI atJ clear

private theorem balanced (inside : s.Interior) (checked : check s.old = true)
    (atPoint : s.cut ∈ s.run.points) : balancedSegments s.new = true := by
  apply List.all_eq_true.mpr
  intro r rm
  apply List.all_eq_true.mpr
  rintro ⟨i,j⟩ seg
  by_cases hc : constrained s.new r i j = true
  · obtain ⟨p, orig⟩ := s.hasSource rm
    have balance : visibleBalance s.new r i j = 0 := by
      rcases s.new_segment_class inside checked atPoint orig seg with empty | ⟨a,b,piece,same,probe⟩
      · exact s.empty_visibleBalance inside checked empty
      · rw [s.visibleBalance_inherits inside checked orig seg same]
        exact balance_of_check checked orig.old_mem piece (s.constrained_inherits inside checked orig seg probe hc)
    simp [hc,balance]
  · simp [hc]

private theorem check_new (inside : s.Interior) (checked : check s.old = true)
    (atPoint : s.cut ∈ s.run.points) : check s.new = true :=
  (s.connections inside checked).check
    ⟨s.ordered inside checked,s.heights checked,s.matched inside checked,s.balanced inside checked atPoint⟩
    (s.heading inside checked)

private def marks (r : Run) : List Junction :=
  r.marks.map fun m => if m.2 = .north then .north else .south

private def connector (a b : Run) : Junction := if b.height < a.height then .east else .west

private def entering : List Run → Run → List Junction
  | [], _ => []
  | a :: pre, r => marks a ++ connector a ((pre ++ [r]).headD r) :: entering pre r

private def leaving (r : Run) : List Run → List Junction
  | [] => []
  | a :: post => connector r a :: word (a :: post)

private theorem word_context (pre : List Run) (r : Run) (post : List Run) :
    word (pre ++ r :: post) = entering pre r ++ marks r ++ leaving r post := by
  induction pre with
  | nil => cases post <;> simp [word,entering,leaving,marks,connector]
  | cons a pre ih =>
    have append : entering (a :: pre) r = marks a ++
        connector a ((pre ++ [r]).headD r) :: entering pre r := rfl
    rw [append, List.append_assoc, List.cons_append, List.append_assoc, List.cons_append, ← List.append_assoc (entering pre r), ← ih]
    cases pre <;> simp [word,marks,connector,List.append_assoc]

private theorem marks_lift (r : Run) : marks (lift r) = marks r := by
  simp [marks,lift,Run.reindex,List.map_map,Function.comp_def]
  intros
  rfl

private theorem connector_lift (r t : Run) : connector (lift r) (lift t) = connector r t := by
  have order : y t.height < y r.height ↔ t.height < r.height := by unfold y; omega
  simp [connector,lift,Run.reindex,order]

private theorem word_lift (runs : List Run) : word (runs.map lift) = word runs := by
  have coord : CoordinateOrder runs x y :=
    ⟨fun _ _ => by unfold x; omega,fun _ _ => by unfold y; omega⟩
  exact coord.word_reindex

private theorem entering_lift (pre : List Run) (r : Run) :
    entering (pre.map lift) (lift r) = entering pre r := by
  induction pre with
  | nil => rfl
  | cons a pre ih =>
    have head : ((pre.map lift ++ [lift r]).headD (lift r)) = lift ((pre ++ [r]).headD r) := by
      cases pre <;> rfl
    simp only [List.map_cons,entering,head,marks_lift,connector_lift,ih]

private theorem entering_early : entering (s.before.map lift) s.early = entering s.before s.run := by
  have h : s.early.height = (lift s.run).height := by simp [early,level,lift,Run.reindex]
  rw [← entering_lift s.before s.run]
  generalize s.before.map lift = pre
  induction pre with
  | nil => rfl
  | cons a pre ih =>
    have head : ((pre ++ [s.early]).headD s.early).height =
        ((pre ++ [lift s.run]).headD (lift s.run)).height := by
      cases pre
      · exact h
      · rfl
    simp only [entering,ih,connector,head]

private theorem leaving_late (checked : check s.old = true) :
    leaving s.late (s.after.map lift) = leaving s.run s.after := by
  cases tail : s.after with
  | nil => rfl
  | cons r rest =>
    have mem : r ∈ s.before ++ s.after := by simp [tail]
    have same : (lift r).height < s.late.height ↔ r.height < s.run.height :=
      (s.level_order (k := 2) (by decide) r (s.other_height checked mem)).2
    rw [List.map_cons,leaving,leaving,connector,connector,← List.map_cons,word_lift]
    simp only [same]

private theorem insert_read (checked : check s.old = true) {before after : List Mark}
    (left : s.run.marks.filter s.earlyMark = before)
    (right : s.run.marks.filter (fun m => !s.earlyMark m) = after) :
    word s.new =
      (entering s.before s.run ++ before.map (fun m => if m.2 = .north then .north else .south)) ++
      (if s.east then .east else .west) :: (if s.east then .east else .west) ::
      (after.map (fun m => if m.2 = .north then .north else .south) ++ leaving s.run s.after) := by
  have first : connector s.early s.bridge = (if s.east then .east else .west) := by
    cases d : s.east <;> simp [connector,early,bridge,level,d,y]
  have second : connector s.bridge s.late = (if s.east then .east else .west) := by
    cases d : s.east <;> simp [connector,bridge,late,level,d,y]
  rw [new, word_context, entering_early]
  change (entering s.before s.run ++ marks s.early ++ connector s.early s.bridge ::
    connector s.bridge s.late :: word (s.late :: s.after.map lift)) = _
  have tailWord : word (s.late :: s.after.map lift) = marks s.late ++ leaving s.run s.after := by
    simpa only [List.nil_append,entering,s.leaving_late checked] using
      word_context [] s.late (s.after.map lift)
  rw [tailWord, first, second]
  simp only [marks,early,late,left,right,List.map_map,Function.comp_def]

private theorem points_before (r : Run) (order : r.wellOrdered = true) :
    r.points.Pairwise (Before r.forward) := by
  have sorted := r.pointsLeftToRight_increasing order
  cases d : r.forward
  · change r.points.Pairwise (fun a b => b < a)
    simpa [Run.pointsLeftToRight,d,List.pairwise_reverse] using sorted
  · change r.points.Pairwise (· < ·)
    simpa [Run.pointsLeftToRight,d] using sorted

private theorem find_scoped_gap (runs : List Run) (nonempty : runs ≠ []) (k : Nat) (bound : k ≤ (word runs).length) :
    ∃ pre r post a, runs = pre ++ r :: post ∧ a ≤ r.marks.length ∧ k = (entering pre r).length + a := by
  induction runs generalizing k with
  | nil => contradiction
  | cons r tail ih =>
    by_cases within : k ≤ r.marks.length
    · exact ⟨[],r,tail,k,rfl,within,by simp [entering]⟩
    · cases tail with
      | nil => simp [word] at bound; omega
      | cons t tail =>
        let smaller := k-r.marks.length-1
        have bounded : smaller ≤ (word (t :: tail)).length := by
          have words : word (r :: t :: tail) = marks r ++ connector r t :: word (t :: tail) := by
            simp [word,marks,connector]
          simp only [words,marks,List.length_append,List.length_map,List.length_cons] at bound
          dsimp [smaller]
          omega
        obtain ⟨pre,p,post,a,eq,ha,index⟩ := ih (List.cons_ne_nil _ _) smaller bounded
        refine ⟨r :: pre,p,post,a,congrArg (r :: ·) eq,ha,?_⟩
        simp only [entering, marks, List.length_append, List.length_map, List.length_cons]
        dsimp [smaller] at index
        omega

private theorem choose_coordinate (r : Run) (ordered : r.wellOrdered = true)
    (k : Nat) (bound : k ≤ r.marks.length) :
    ∃ x₀, r.left ≤ x₀ ∧ x₀ < r.right ∧ x₀ ∈ r.points ∧
      r.marks.filter (fun m => if r.forward then m.1 ≤ x₀ else x₀ < m.1) = r.marks.take k ∧
      r.marks.filter (fun m => !(if r.forward then m.1 ≤ x₀ else x₀ < m.1) : Mark → Bool) = r.marks.drop k := by
  have length : r.points.length = r.marks.length+2 := by simp [Run.points]
  let a := r.points[k]'(by omega)
  let b := r.points[k+1]'(by omega)
  let c := if r.forward then a else b
  have orderedAt {i j : Nat} (hi : i < r.points.length) (hj : j < r.points.length) (lt : i < j) :
      Before r.forward r.points[i] r.points[j] :=
    List.pairwise_iff_getElem.mp (points_before r ordered) i j hi hj lt
  have ab : Before r.forward a b := orderedAt (by omega) (by omega) (Nat.lt_succ_self _)
  have am : a ∈ r.points := List.getElem_mem _
  have bm : b ∈ r.points := List.getElem_mem _
  have aSpan := r.point_between_edges ordered am
  have bSpan := r.point_between_edges ordered bm
  have keep {i : Nat} (hi : i < r.marks.length) :
      (if r.forward then r.marks[i].1 ≤ c else c < r.marks[i].1) ↔ i < k := by
    have reads : r.points[i+1]'(by omega) = r.marks[i].1 := by
      simp only [Run.points,List.cons_append,List.getElem_cons_succ,
        List.getElem_append_left (show i < (r.marks.map Prod.fst).length by simpa using hi),List.getElem_map]
    by_cases early : i < k
    · apply iff_of_true _ early
      cases d : r.forward
      · have h := orderedAt (i := i+1) (j := k+1) (by omega) (by omega) (by omega)
        rw [reads] at h
        simpa [Before,d,c,b] using h
      · rcases Nat.lt_or_eq_of_le (show i+1 ≤ k by omega) with lt | eq
        · have h := orderedAt (i := i+1) (j := k) (by omega) (by omega) lt
          rw [reads] at h
          simpa [c,d] using (show r.marks[i].1 < a from by simpa [Before,d,a] using h).le
        · have equal : r.marks[i].1 = a := reads.symm.trans (by simp [a,eq])
          simpa [c,d] using equal.le
    · apply iff_of_false _ early
      cases d : r.forward
      · rcases Nat.lt_or_eq_of_le (show k+1 ≤ i+1 by omega) with lt | eq
        · have h := orderedAt (i := k+1) (j := i+1) (by omega) (by omega) lt
          rw [reads] at h
          simpa [c,d] using (show r.marks[i].1 < b from by simpa [Before,d,b] using h).not_gt
        · have equal : r.marks[i].1 = b := reads.symm.trans (by simp [b,← eq])
          simpa [c,d] using equal.not_gt
      · have h := orderedAt (i := k) (j := i+1) (by omega) (by omega) (by omega)
        rw [reads] at h
        simpa [c,d] using (show a < r.marks[i].1 from by simpa [Before,d,a] using h).not_ge
  let pick (m : Mark) : Bool := if r.forward then m.1 ≤ c else c < m.1
  have head (m : Mark) (mem : m ∈ r.marks.take k) : pick m = true := by
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp mem
    have hk : i < k := by simp only [List.length_take] at hi; omega
    have hm : i < r.marks.length := by simp only [List.length_take] at hi; omega
    have yes := (keep hm).mpr hk
    cases d : r.forward <;> simpa [pick,d] using yes
  have tail (m : Mark) (mem : m ∈ r.marks.drop k) : pick m = false := by
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp mem
    have hm : k+i < r.marks.length := by simp only [List.length_drop] at hi; omega
    have no := (keep hm).not.mpr (by omega : ¬ k+i < k)
    cases d : r.forward <;> simpa [pick,d] using no
  have filters : (r.marks.filter pick = r.marks.take k) ∧
      (r.marks.filter (fun m => !pick m) = r.marks.drop k) := by
    conv in r.marks.filter _ => rw [← List.take_append_drop k r.marks, List.filter_append]
    conv in r.marks.filter _ => rw [← List.take_append_drop k r.marks, List.filter_append]
    have a₁ : (r.marks.take k).filter pick = r.marks.take k := List.filter_eq_self.mpr head
    have b₁ : (r.marks.drop k).filter pick = [] := List.filter_eq_nil_iff.mpr (fun m hm => by simp [tail m hm])
    have a₂ : (r.marks.take k).filter (fun m => !pick m) = [] :=
      List.filter_eq_nil_iff.mpr (fun m hm => by simp [head m hm])
    have b₂ : (r.marks.drop k).filter (fun m => !pick m) = r.marks.drop k :=
      List.filter_eq_self.mpr (fun m hm => by simp [tail m hm])
    rw [a₁,b₁,a₂,b₂,List.append_nil,List.nil_append]
    exact ⟨rfl,rfl⟩
  refine ⟨c,?_ ,?_ ,?_,filters.1,filters.2⟩
  · cases d : r.forward
    · simpa [c,d] using bSpan.1
    · simpa [c,d] using aSpan.1
  · cases d : r.forward
    · simpa [c,d] using (show b < a from by simpa [Before,d] using ab).trans_le aSpan.2
    · simpa [c,d] using (show a < b from by simpa [Before,d] using ab).trans_le bSpan.2
  · cases d : r.forward
    · simpa [c,d] using bm
    · simpa [c,d] using am

private theorem Source.span_bounds {s : TurnPairInsertion} {p r : Run} (rel : s.Source p r)
    (inside : s.Interior) : x p.left ≤ r.left ∧ r.right ≤ x p.right := by
  obtain ⟨spans, bl, br⟩ := s.spans inside
  have lo := inside.1
  have hi := inside.2
  have lowerBound : x s.run.left ≤ TurnPairInsertion.lower s.cut := by simp [x,TurnPairInsertion.lower]; omega
  have upperBound : upper s.cut ≤ x s.run.right := by simp [x,upper]; omega
  cases rel with
  | lifted _ => exact ⟨(lifts _).1.ge,(lifts _).2.1.le⟩
  | early =>
    split at spans
    · rw [spans.1,spans.2.1]
      exact ⟨le_rfl,upperBound⟩
    · rw [spans.2.2.1,spans.2.2.2]
      exact ⟨lowerBound,le_rfl⟩
  | late =>
    split at spans
    · rw [spans.2.2.1,spans.2.2.2]
      exact ⟨lowerBound,le_rfl⟩
    · rw [spans.1,spans.2.1]
      exact ⟨le_rfl,upperBound⟩
  | bridge => rw [bl,br]; exact ⟨lowerBound,upperBound⟩

private theorem exists_extreme_finish (inside : s.Interior)
    {pre : List Run} {last : Run} (read : s.old = pre ++ [last])
    (extreme : ∀ r ∈ pre, if last.forward then r.right < last.finish else last.finish < r.left) :
    ∃ pre' last', s.new = pre' ++ [last'] ∧
      ∀ r ∈ pre', if last'.forward then r.right < last'.finish else last'.finish < r.left := by
  have lift_finish (r : Run) : (lift r).finish = x r.finish := rfl
  have scaled {p r : Run} (origin : s.Source p r) (atPre : p ∈ pre) :
      if last.forward then r.right < x last.finish else x last.finish < r.left := by
    have old := extreme p atPre
    have bounds := origin.span_bounds inside
    cases dir : last.forward <;> simp only [dir, Bool.false_eq_true, ↓reduceIte, x] at bounds old ⊢ <;> omega
  by_cases empty : s.after = []
  · have old : s.before ++ [s.run] = pre ++ [last] := by simpa [old,empty] using read
    have same : s.run = last := by simpa using congrArg List.getLast? old
    have first : s.before = pre := List.append_cancel_right (same ▸ old)
    refine ⟨s.before.map lift ++ [s.early,s.bridge],s.late,by simp [new,empty],?_⟩
    intro r mem
    have dir := (s.directions inside).2.2.trans (congrArg Run.forward same)
    change (if s.late.forward then r.right < x s.run.finish else x s.run.finish < r.left)
    rw [dir,same]
    rcases List.mem_append.mp mem with lifted | new
    · obtain ⟨p,pm,rfl⟩ := List.mem_map.mp lifted
      exact scaled (.lifted (List.mem_append_left _ pm)) (first ▸ pm)
    · rw [← same]
      obtain ⟨spans,bl,br⟩ := s.spans inside
      have lo := inside.1
      have hi := inside.2
      simp only [List.mem_cons, List.not_mem_nil, or_false] at new
      cases heading : s.run.forward
      · simp only [heading, Bool.false_eq_true, ↓reduceIte] at spans ⊢
        have le : s.run.finish ≤ s.run.start := by simpa [Run.forward] using heading
        have finish : s.run.finish = s.run.left := (Nat.min_eq_right le).symm
        rw [finish]
        rcases new with rfl | rfl
        · rw [spans.2.2.1]
          change 6 * s.run.left < 6 * s.cut + 2
          omega
        · rw [bl]
          change 6 * s.run.left < 6 * s.cut + 2
          omega
      · simp only [heading, ↓reduceIte] at spans ⊢
        have lt : s.run.start < s.run.finish := by simpa [Run.forward] using heading
        have finish : s.run.finish = s.run.right := (Nat.max_eq_right lt.le).symm
        rw [finish]
        rcases new with rfl | rfl
        · rw [spans.2.1]
          change 6 * s.cut + 4 < 6 * s.run.right
          omega
        · rw [br]
          change 6 * s.cut + 4 < 6 * s.run.right
          omega
  · let after := s.after.dropLast
    let ending := s.after.getLast empty
    have tail : s.after = after ++ [ending] := (List.dropLast_append_getLast empty).symm
    have old : (s.before ++ s.run :: after) ++ [ending] = pre ++ [last] := by
      simpa [old,tail,List.append_assoc] using read
    have same : ending = last := by
      simpa only [List.getLast?_append, List.getLast?_singleton, Option.some_or, Option.some.injEq]
        using congrArg List.getLast? old
    have preEq : s.before ++ s.run :: after = pre := List.append_cancel_right (same ▸ old)
    refine ⟨s.before.map lift ++ s.early :: s.bridge :: s.late :: after.map lift,
      lift last, by simp [new,tail,same],?_⟩
    intro r mem
    rw [(lifts last).2.2, lift_finish]
    have source : ∃ p ∈ pre, s.Source p r := by
      simp only [List.mem_append, List.mem_map, List.mem_cons] at mem
      rcases mem with ⟨p,pm,rfl⟩ | rfl | rfl | rfl | ⟨p,pm,rfl⟩
      · exact ⟨p,preEq ▸ List.mem_append_left _ pm,.lifted (List.mem_append_left _ pm)⟩
      · exact ⟨s.run,preEq ▸ List.mem_append_right _ List.mem_cons_self,.early⟩
      · exact ⟨s.run,preEq ▸ List.mem_append_right _ List.mem_cons_self,.bridge⟩
      · exact ⟨s.run,preEq ▸ List.mem_append_right _ List.mem_cons_self,.late⟩
      · exact ⟨p,preEq ▸ List.mem_append_right _ (List.mem_cons_of_mem _ pm),
          .lifted (List.mem_append_right _ (tail.symm ▸ List.mem_append_left _ pm))⟩
    obtain ⟨p,atPre,origin⟩ := source
    exact scaled origin atPre

end TurnPairInsertion

open TurnPairInsertion in
private theorem exists_insertion_of_checked {runs : List Run} {leading trailing : List Junction}
    (reads : word runs = leading ++ trailing) (checked : check runs = true) (east : Bool) :
    ∃ ins : TurnPairInsertion, ins.old = runs ∧ ins.Interior ∧ check ins.new = true ∧
      word ins.new = leading ++ (if east then .east else .west) :: (if east then .east else .west) :: trailing := by
  have nonempty : runs ≠ [] := by
    rintro rfl
    cases checked
  have bound : leading.length ≤ (word runs).length := by simp [reads]
  obtain ⟨pre,r,post,k,parts,markBound,position⟩ := find_scoped_gap runs nonempty leading.length bound
  have oldChecked : check (pre ++ r :: post) = true := parts ▸ checked
  have ordered := List.all_eq_true.mp (ordered_of_check oldChecked) r
    (List.mem_append_right _ List.mem_cons_self)
  obtain ⟨cut, lo, hi, point, before, after⟩ := choose_coordinate r ordered k markBound
  let ins : TurnPairInsertion := ⟨pre,r,post,cut,east⟩
  have current : check ins.old = true := oldChecked
  have readsNew := ins.insert_read current before after
  have readOld : word runs =
      (entering pre r ++ (r.marks.take k).map (fun m => if m.2 = .north then .north else .south)) ++
      ((r.marks.drop k).map (fun m => if m.2 = .north then .north else .south) ++ leaving r post) := by
    rw [parts,word_context]
    unfold marks
    conv_lhs => rw [← List.take_append_drop k r.marks, List.map_append]
    simp only [List.append_assoc]
  obtain ⟨prefixRead,suffixRead⟩ := List.append_inj (readOld.symm.trans reads) (by
    simp only [List.length_append,List.length_map,List.length_take,Nat.min_eq_left markBound]
    exact position.symm)
  exact ⟨ins,parts.symm,⟨lo,hi⟩,ins.check_new ⟨lo,hi⟩ current point,
    by simpa only [ins,prefixRead,suffixRead] using readsNew⟩

/-- One pair of equal turns can be inserted at any gap of a checked
ray diagram. The new turns lie in a narrow interval beside the gap's
left endpoint. All original ray abscissas retain their order. -/
theorem exists_check_insert_turn_pair {runs : List Run} {leading trailing : List Junction}
    (reads : word runs = leading ++ trailing) (checked : check runs = true) (east : Bool) :
    ∃ newRuns, word newRuns = leading ++ (if east then .east else .west) ::
      (if east then .east else .west) :: trailing ∧ check newRuns = true := by
  obtain ⟨ins, _, _, valid, read⟩ := exists_insertion_of_checked reads checked east
  exact ⟨ins.new,read,valid⟩

/-- Equal-turn insertion also preserves a terminal endpoint beyond every
other run, even when the insertion subdivides the terminal run itself. -/
theorem exists_check_insert_turn_pair_of_extreme_finish {pre : List Run} {last : Run}
    {leading trailing : List Junction}
    (reads : word (pre ++ [last]) = leading ++ trailing)
    (checked : check (pre ++ [last]) = true)
    (extreme : ∀ s ∈ pre, if last.forward then s.right < last.finish else last.finish < s.left)
    (east : Bool) :
    ∃ pre' last', check (pre' ++ [last']) = true ∧
      word (pre' ++ [last']) = leading ++ (if east then .east else .west) ::
        (if east then .east else .west) :: trailing ∧
      ∀ s ∈ pre', if last'.forward then s.right < last'.finish else last'.finish < s.left := by
  obtain ⟨ins, old, inside, valid, read⟩ := exists_insertion_of_checked reads checked east
  obtain ⟨pre',last',new,exposed⟩ := ins.exists_extreme_finish inside old extreme
  exact ⟨pre',last',new ▸ valid,new ▸ read,exposed⟩

end MapFolding.RayDiagram

namespace MapFolding.GluingCandidate

/-- Morgan's cached search accepts a word obtained by inserting a pair
of east turns or a pair of west turns into any accepted word. -/
theorem solveWordCached_insert_turn_pair (leading trailing : List Junction) (east : Bool)
    (accepted : solveWordCached (leading ++ trailing) = true) :
    solveWordCached (leading ++ (if east then .east else .west) ::
      (if east then .east else .west) :: trailing) = true := by
  obtain ⟨runs, read, checked⟩ := (AcceptedGap.solveWordCached_iff_diagram _).mp accepted
  exact (AcceptedGap.solveWordCached_iff_diagram _).mpr
    (RayDiagram.exists_check_insert_turn_pair read checked east)

end MapFolding.GluingCandidate
