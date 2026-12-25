import MapFolding.RayTurnPairInsertionCore

/-! Centerline connectivity and segment-balance preservation for
equal-turn insertion. -/

namespace MapFolding.RayDiagram

open RayMatching

namespace TurnPairInsertion

variable (s : TurnPairInsertion)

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

theorem check_new (inside : s.Interior) (checked : check s.old = true)
    (atPoint : s.cut ∈ s.run.points) : check s.new = true :=
  (s.connections inside checked).check
    ⟨s.ordered inside checked,s.heights checked,s.matched inside checked,s.balanced inside checked atPoint⟩
    (s.heading inside checked)

end TurnPairInsertion

end MapFolding.RayDiagram
