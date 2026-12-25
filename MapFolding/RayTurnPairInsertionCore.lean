import MapFolding.RaySplice
import MapFolding.BoundaryFiniteCaps

/-! Inserting two same-sign turns inside an existing horizontal gap. -/

namespace MapFolding.RayDiagram

open RayMatching

structure TurnPairInsertion where
  before : List Run
  run : Run
  after : List Run
  cut : Nat
  east : Bool

namespace TurnPairInsertion

variable (s : TurnPairInsertion)

def old : List Run := s.before ++ s.run :: s.after
def x (t : Nat) : Nat := 6*t
def y (v : Nat) : Nat := 3*v+2
def lower (t : Nat) : Nat := x t+2
def upper (t : Nat) : Nat := x t+4
def probe (t : Nat) : Nat := x t+5

def lift (r : Run) : Run := r.reindex x y

def startCut : Nat := if s.run.forward then upper s.cut else lower s.cut
def endCut : Nat := if s.run.forward then lower s.cut else upper s.cut

def level (offset : Nat) : Nat :=
  if s.east then y s.run.height-offset else y s.run.height+offset

def earlyMark (m : Mark) : Bool :=
  if s.run.forward then m.1 ≤ s.cut else s.cut < m.1

def early : Run :=
  ⟨x s.run.start, s.startCut, s.level 0,
    (s.run.marks.filter s.earlyMark).map (fun m => (x m.1,m.2))⟩
def bridge : Run := ⟨s.startCut,s.endCut,s.level 1,[]⟩
def late : Run :=
  ⟨s.endCut,x s.run.finish,s.level 2,
    (s.run.marks.filter (fun m => !s.earlyMark m)).map (fun m => (x m.1,m.2))⟩

def new : List Run :=
  s.before.map lift ++ s.early :: s.bridge :: s.late :: s.after.map lift

def Interior : Prop := s.run.left ≤ s.cut ∧ s.cut < s.run.right

theorem old_mem : s.run ∈ s.old := by simp [old]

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

theorem spans (inside : s.Interior) :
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

theorem directions (inside : s.Interior) :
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

theorem lifts (r : Run) :
    (lift r).left = x r.left ∧ (lift r).right = x r.right ∧
    (lift r).forward = r.forward := by
  simp [lift, Run.reindex, Run.left, Run.right, Run.forward, x, min_def, max_def]

private theorem levels_bounded (k : Nat) (small : k ≤ 2) :
    3*s.run.height ≤ s.level k ∧ s.level k < 3*(s.run.height+1) + 2 := by
  unfold level y
  split_ifs <;> omega

theorem level_order {k : Nat} (small : k ≤ 2) (r : Run) (diff : r.height ≠ s.run.height) :
    (s.level k < (lift r).height ↔ s.run.height < r.height) ∧
    ((lift r).height < s.level k ↔ r.height < s.run.height) := by
  have bound := s.levels_bounded k small
  change (s.level k < y r.height ↔ _) ∧ (y r.height < s.level k ↔ _)
  unfold y
  omega

theorem covers_lift (r : Run) (t : Nat) :
    (lift r).covers (x t) = r.covers t := by
  obtain ⟨l,r',_⟩ := lifts r
  apply Bool.eq_iff_iff.mpr
  simp only [Run.covers, l, r', Bool.and_eq_true, decide_eq_true_eq, x]
  omega

theorem spans_at_unit (s : TurnPairInsertion) (inside : s.Interior) (t : Nat) :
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

theorem other_mem {r : Run} (h : r ∈ s.before ++ s.after) : r ∈ s.old := by
  simp only [old, List.mem_append, List.mem_cons] at *
  exact h.elim Or.inl (fun tail => Or.inr (Or.inr tail))

theorem other_height {r : Run} (checked : check s.old = true) (mem : r ∈ s.before ++ s.after) :
    r.height ≠ s.run.height := by
  have heights := heights_nodup_of_check checked
  simp only [old, List.map_append, List.map_cons, List.nodup_append', List.nodup_cons,
    List.disjoint_cons_right] at heights
  intro same
  rcases List.mem_append.mp mem with left | right
  · exact heights.2.2.1 (same ▸ List.mem_map_of_mem (f := Run.height) left)
  · exact heights.2.1.1 (same ▸ List.mem_map_of_mem (f := Run.height) right)

inductive Source : Run → Run → Prop where
  | lifted {r} : r ∈ s.before ++ s.after → Source r (lift r)
  | early : Source s.run s.early
  | bridge : Source s.run s.bridge
  | late : Source s.run s.late

theorem Source.old_mem {s : TurnPairInsertion} {p r : Run} (rel : s.Source p r) : p ∈ s.old := by
  cases rel with
  | lifted hm => exact s.other_mem hm
  | early | bridge | late => exact s.old_mem

theorem Source.new_mem {s : TurnPairInsertion} {p r : Run} (rel : s.Source p r) : r ∈ s.new := by
  cases rel with
  | lifted hm => exact s.lift_mem hm
  | early => exact s.early_mem
  | bridge => exact s.bridge_mem
  | late => exact s.late_mem

theorem hasSource {r : Run} (mem : r ∈ s.new) : ∃ p, s.Source p r := by
  rcases s.member mem with ⟨p, hm, rfl⟩ | rfl | rfl | rfl
  · exact ⟨p,.lifted hm⟩
  · exact ⟨s.run,.early⟩
  · exact ⟨s.run,.bridge⟩
  · exact ⟨s.run,.late⟩

theorem Source.lower {s : TurnPairInsertion} {p q r t : Run} (fromP : s.Source p r) (fromQ : s.Source q t)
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

theorem Source.covers_old {s : TurnPairInsertion} {p r : Run} (rel : s.Source p r) (inside : s.Interior)
    {t : Nat} (covers : r.covers (x t) = true) : p.covers t = true := by
  have ⟨mid,left,right⟩ := s.spans_at_unit inside t
  cases rel with
  | lifted => rwa [covers_lift] at covers
  | early => exact (left.mp covers).1
  | bridge => rw [mid] at covers; contradiction
  | late => exact (right.mp covers).1

theorem covering_source {p : Run} (mem : p ∈ s.old) (inside : s.Interior)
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

theorem old_height_injective (checked : check s.old = true) {p q : Run}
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

theorem Source.lower_at_point {s : TurnPairInsertion} {p q r t : Run} (fromR : s.Source p r) (fromT : s.Source q t)
    (inside : s.Interior) (checked : check s.old = true) {a : Nat}
    (rCover : r.covers (x a) = true) (tCover : t.covers (x a) = true) :
    r.height < t.height ↔ p.height < q.height := by
  by_cases different : p.height = q.height
  · obtain rfl := s.old_height_injective checked fromR.old_mem fromT.old_mem different
    obtain rfl := fromR.same_at_point fromT inside checked rCover tCover
    simp
  · exact fromR.lower fromT different

theorem Source.mark_origin {s : TurnPairInsertion} {p r : Run} (rel : s.Source p r) (inside : s.Interior)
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

theorem matched (inside : s.Interior) (checked : check s.old = true) :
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

def Before (dir : Bool) (a b : Nat) : Prop := if dir then a < b else b < a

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

theorem ordered (inside : s.Interior) (checked : check s.old = true) :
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

theorem heights (checked : check s.old = true) : (s.new.map Run.height).Nodup := by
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
end TurnPairInsertion

end MapFolding.RayDiagram
