import MapFolding.RayReversal
import MapFolding.RayTurnPairInsertion

/-! Contract a pair of descending connectors joined by an unmarked run.
Open a horizontal gap along that run and splice its two neighbors. Runs
between the neighbors separate into two groups on opposite sides of
the splice, so their heights can be adjusted without changing their
order at any common abscissa. At ordinary gaps, the only rays whose
visibility changes are those previously ending at the deleted run.
At the splice, balance adds across the two surviving pieces. -/

namespace MapFolding.RayDiagram

open RayMatching

private structure EastTurnPair where
  before : List Run
  entry : Run
  emptyRun : Run
  exit : Run
  after : List Run

namespace EastTurnPair

variable (s : EastTurnPair)

private def old : List Run := s.before ++ s.entry :: s.emptyRun :: s.exit :: s.after
private def outside : List Run := s.before ++ s.after
private def leftCut : Nat := s.emptyRun.finish
private def rightCut : Nat := s.emptyRun.start
private def width : Nat := s.rightCut-s.leftCut+1

private structure Valid (s : EastTurnPair) : Prop where
  path : RunConnections s.old
  runs : RunConditions s.old
  forward : s.entry.forward = true
  firstDown : s.emptyRun.height < s.entry.height
  secondDown : s.exit.height < s.emptyRun.height
  emptyMarks : s.emptyRun.marks = []

private def inHeightBand (r : Run) : Prop := s.exit.height < r.height ∧ r.height < s.entry.height

private def splitAt (r : Run) : Nat :=
  if r.height < s.emptyRun.height then s.leftCut else s.rightCut

private def staysLeft (r : Run) : Prop := r.right < s.splitAt r

private instance (r : Run) : Decidable (s.inHeightBand r) := by unfold inHeightBand; infer_instance
private instance (r : Run) : Decidable (s.staysLeft r) := by unfold staysLeft; infer_instance

private def xMap (r : Run) (x : Nat) : Nat :=
  if s.rightCut < x ∨ (s.leftCut ≤ x ∧ r.height < s.emptyRun.height) then x+s.width else x

private def yMap (r : Run) : Nat :=
  if s.exit.height < r.height ∧ ¬ (s.inHeightBand r ∧ s.staysLeft r)
    then r.height + s.entry.height+1 else r.height

private def lift (r : Run) : Run := r.reindex (s.xMap r) (fun _ => s.yMap r)

private def merged : Run :=
  ⟨s.xMap s.entry s.entry.start, s.xMap s.exit s.exit.finish, s.entry.height,
    s.entry.marks.map (fun m => (s.xMap s.entry m.1,m.2)) ++
      s.exit.marks.map (fun m => (s.xMap s.exit m.1,m.2))⟩

private def new : List Run := s.before.map s.lift ++ s.merged :: s.after.map s.lift

private theorem entry_mem : s.entry ∈ s.old := by simp [old]
private theorem empty_mem : s.emptyRun ∈ s.old := by simp [old]
private theorem exit_mem : s.exit ∈ s.old := by simp [old]

private theorem outside_mem {r : Run} (mem : r ∈ s.outside) : r ∈ s.old := by
  simp only [outside,old,List.mem_append,List.mem_cons] at *
  tauto

private theorem adjacent {α : Type} (bs as : List α) (a b : α) :
    (a,b) ∈ (bs ++ a :: b :: as).zip (bs ++ a :: b :: as).tail := by
  induction bs with
  | nil => exact List.mem_cons_self
  | cons p tail ih => cases tail <;> simp_all

private theorem entry_join (valid : s.Valid) : joins s.old s.entry s.emptyRun = true :=
  valid.path.connectors s.entry s.emptyRun (adjacent s.before (s.exit :: s.after) s.entry s.emptyRun)

private theorem exit_join (valid : s.Valid) : joins s.old s.emptyRun s.exit = true := by
  apply valid.path.connectors
  simpa only [old,List.append_assoc,List.singleton_append] using
    adjacent (s.before ++ [s.entry]) s.after s.emptyRun s.exit

private theorem weak_bounds (valid : s.Valid) :
    s.entry.start < s.rightCut ∧ s.leftCut < s.rightCut ∧ s.leftCut < s.exit.finish := by
  have first := s.entry_join valid
  have second := s.exit_join valid
  simp only [joins,Bool.and_eq_true,beq_iff_eq,bne_iff_ne] at first second
  have aDir : s.entry.start < s.entry.finish := by simpa [Run.forward] using valid.forward
  have bDir : s.emptyRun.forward = false := by
    cases dir : s.emptyRun.forward
    · rfl
    · exact (first.1.2 (valid.forward.trans dir.symm)).elim
  have cDir : s.exit.start < s.exit.finish := by
    cases dir : s.exit.forward
    · exact (second.1.2 (bDir.trans dir.symm)).elim
    · simpa [Run.forward] using dir
  have bOrd := List.all_eq_true.mp valid.runs.ordered s.emptyRun s.empty_mem
  have bRev : s.emptyRun.finish < s.emptyRun.start := by
    have le : s.emptyRun.finish ≤ s.emptyRun.start := by simpa [Run.forward] using bDir
    exact lt_of_le_of_ne le (s.emptyRun.start_ne_finish bOrd).symm
  exact ⟨by rwa [rightCut, ← first.1.1], bRev, by rwa [leftCut, second.1.1]⟩

private theorem connected (valid : s.Valid) :
    s.entry.finish = s.rightCut ∧ s.exit.start = s.leftCut := by
  have ab := s.entry_join valid
  have bc := s.exit_join valid
  simp only [joins,Bool.and_eq_true,beq_iff_eq] at ab bc
  exact ⟨ab.1.1,bc.1.1.symm⟩

private theorem xMap_strict (r : Run) : StrictMono (s.xMap r) := by
  intro x z lt
  have mono : s.rightCut < x ∨ (s.leftCut ≤ x ∧ r.height < s.emptyRun.height) →
      s.rightCut < z ∨ (s.leftCut ≤ z ∧ r.height < s.emptyRun.height) := by omega
  unfold xMap
  split_ifs <;> omega

private theorem upper_part {r : Run} (low : ¬ r.height < s.emptyRun.height) (x : Nat) :
    s.xMap r x = if s.rightCut < x then x+s.width else x := by simp [xMap,low]

private theorem lower_part {r : Run} (valid : s.Valid) (low : r.height < s.emptyRun.height) (x : Nat) :
    s.xMap r x = if s.leftCut ≤ x then x+s.width else x := by
  have cuts := (s.weak_bounds valid).2.1
  have test : s.rightCut < x ∨ (s.leftCut ≤ x ∧ r.height < s.emptyRun.height) ↔ s.leftCut ≤ x :=
    ⟨by omega, fun h => Or.inr ⟨h,low⟩⟩
  simp only [xMap,test]

private theorem lift_span (r : Run) :
    (s.lift r).left = s.xMap r r.left ∧ (s.lift r).right = s.xMap r r.right ∧
      (s.lift r).forward = r.forward := by
  have mono := s.xMap_strict r
  unfold lift Run.reindex Run.left Run.right Run.forward
  simp only [mono.lt_iff_lt, min_def,max_def,mono.le_iff_le]
  split_ifs <;> simp

private theorem lift_ordered (valid : s.Valid) {r : Run} (mem : r ∈ s.old) :
    (s.lift r).wellOrdered = true := by
  have order : CoordinateOrder [r] (s.xMap r) (fun _ => s.yMap r) := by
    refine ⟨fun _ _ => (s.xMap_strict r).lt_iff_lt, ?_⟩
    simp [heights]
  exact (order.wellOrdered List.mem_cons_self).trans (List.all_eq_true.mp valid.runs.ordered r mem)

private theorem outside_height (valid : s.Valid) {r : Run} (mem : r ∈ s.outside) :
    r.height ≠ s.entry.height ∧ r.height ≠ s.emptyRun.height ∧ r.height ≠ s.exit.height := by
  let gone := [s.entry.height,s.emptyRun.height,s.exit.height]
  have rearrange : (s.old.map Run.height).Perm ((s.outside.map Run.height) ++ gone) := by
    unfold old outside
    simp only [List.map_append,List.map_cons,List.append_assoc]
    apply List.Perm.append_left
    exact List.perm_append_comm (l₁ := gone)
  have sep := (List.nodup_append.mp (rearrange.nodup_iff.mp valid.runs.heights)).2.2
  have distinct (h : Nat) (goneMem : h ∈ gone) : r.height ≠ h :=
    sep _ (List.mem_map_of_mem mem) _ goneMem
  exact ⟨distinct _ (by simp [gone]),distinct _ (by simp [gone]),distinct _ (by simp [gone])⟩

private theorem outside_clear (valid : s.Valid) {r : Run} (mem : r ∈ s.outside)
    (band : s.inHeightBand r) : r.covers (s.splitAt r) = false := by
  have different := (s.outside_height valid mem).2.1
  have limits := valid.firstDown
  have limits' := valid.secondDown
  by_cases lower : r.height < s.emptyRun.height
  · have join := s.exit_join valid
    simp only [joins,Bool.and_eq_true,List.all_eq_true,Bool.not_eq_true_eq_eq_false,
      Bool.and_eq_false_imp,decide_eq_true_eq] at join
    exact (by
      simpa only [splitAt,lower,ite_true,leftCut] using
        join.2 r (s.outside_mem mem) (by
          simp only [min_eq_right limits'.le,max_eq_left limits'.le,inHeightBand] at *
          exact ⟨band.1,lower⟩))
  · have join := s.entry_join valid
    simp only [joins,Bool.and_eq_true,List.all_eq_true,Bool.not_eq_true_eq_eq_false,
      Bool.and_eq_false_imp,decide_eq_true_eq] at join
    rw [(s.connected valid).1] at join
    exact (by
      simpa only [splitAt,lower,ite_false] using
        join.2 r (s.outside_mem mem) (by
          simp only [min_eq_right limits.le,max_eq_left limits.le,inHeightBand] at *
          exact ⟨by omega,band.2⟩))

private def splitColumn : Nat := s.rightCut+1

private theorem splitColumn_eq (valid : s.Valid) : s.splitColumn = s.leftCut+s.width := by
  have cuts := (s.weak_bounds valid).2.1
  unfold splitColumn width
  omega

private theorem lift_left (valid : s.Valid) {r : Run} (left : s.staysLeft r) :
    (s.lift r).right < s.splitColumn := by
  unfold staysLeft splitAt at left
  rw [(s.lift_span r).2.1]
  unfold splitColumn
  by_cases lower : r.height < s.emptyRun.height
  · simp only [lower,ite_true] at left
    rw [s.lower_part valid lower,ite_eq_right (Nat.not_le_of_gt left)]
    have cuts := (s.weak_bounds valid).2.1
    omega
  · simp only [lower,ite_false] at left
    rw [s.upper_part lower,ite_eq_right (Nat.not_lt_of_ge left.le)]
    omega

private theorem lift_right (valid : s.Valid) {r : Run} (mem : r ∈ s.outside)
    (band : s.inHeightBand r) (right : ¬ s.staysLeft r) : s.splitColumn ≤ (s.lift r).left := by
  have clear := s.outside_clear valid mem band
  simp only [Run.covers,Bool.and_eq_false_imp,decide_eq_true_eq,decide_eq_false_iff_not,staysLeft] at clear right
  have low : s.splitAt r < r.left := by omega
  rw [(s.lift_span r).1,s.splitColumn_eq valid]
  by_cases lower : r.height < s.emptyRun.height
  · simp only [splitAt,lower,ite_true] at low
    rw [s.lower_part valid lower,ite_eq_left low.le]
    omega
  · simp only [splitAt,lower,ite_false] at low
    rw [s.upper_part lower,ite_eq_left low]
    have cuts := (s.weak_bounds valid).2.1
    omega

private theorem left_height (valid : s.Valid) {r : Run} (mem : r ∈ s.outside)
    {x : Nat} (before : x < s.splitColumn) (covers : (s.lift r).left ≤ x) :
    s.yMap r < s.entry.height ↔ r.height < s.entry.height := by
  have different := s.outside_height valid mem
  by_cases band : s.inHeightBand r
  · have left : s.staysLeft r := by
      by_contra right
      have bounds := s.lift_right valid mem band right
      omega
    have lower := band.1
    simp [yMap,band,left]
  · simp only [yMap,band,false_and,not_false_eq_true,and_true]
    unfold inHeightBand at band
    split_ifs <;> omega

private theorem right_height (valid : s.Valid) {r : Run} (mem : r ∈ s.outside)
    {x : Nat} (after : s.splitColumn ≤ x) (covers : x ≤ (s.lift r).right) :
    s.yMap r < s.entry.height ↔ r.height < s.exit.height := by
  have different := s.outside_height valid mem
  have order := valid.secondDown.trans valid.firstDown
  by_cases band : s.inHeightBand r
  · have notLeft : ¬ s.staysLeft r := by
      intro left
      have bounds := s.lift_left valid left
      omega
    have lower := band.1
    have upper := band.2
    simp [yMap,band,notLeft,lower, Nat.not_lt_of_ge lower.le] ; omega
  · simp only [yMap,band,false_and,not_false_eq_true,and_true]
    unfold inHeightBand at band
    split_ifs <;> omega

private theorem outside_order_at (valid : s.Valid) {r t : Run}
    (mr : r ∈ s.outside) (mt : t ∈ s.outside) {x : Nat}
    (rCovers : (s.lift r).left ≤ x ∧ x ≤ (s.lift r).right)
    (tCovers : (s.lift t).left ≤ x ∧ x ≤ (s.lift t).right) :
    s.yMap r < s.yMap t ↔ r.height < t.height := by
  have sep {a b : Run} (ma : a ∈ s.outside) (ha : s.inHeightBand a ∧ ¬ s.staysLeft a)
      (hb : s.staysLeft b) (left : (s.lift a).left ≤ x) (right : x ≤ (s.lift b).right) : False := by
    have hi := s.lift_right valid ma ha.1 ha.2
    have lo := s.lift_left valid hb
    omega
  have dr := s.outside_height valid mr
  have dt := s.outside_height valid mt
  have order := valid.secondDown.trans valid.firstDown
  unfold yMap
  split_ifs with hr ht ht
  · omega
  · have impossible : ¬ (r.height < t.height) := by
      intro rt
      have lo : s.exit.height < t.height := hr.1.trans rt
      have left : s.inHeightBand t ∧ s.staysLeft t := by tauto
      have rg : s.inHeightBand r := ⟨hr.1, rt.trans left.1.2⟩
      exact sep mr ⟨rg, fun h => hr.2 ⟨rg,h⟩⟩ left.2 rCovers.1 tCovers.2
    omega
  · have trueOrder : r.height < t.height := by
      by_contra rt
      have lo : s.exit.height < r.height := ht.1.trans_le (Nat.le_of_not_gt rt)
      have left : s.inHeightBand r ∧ s.staysLeft r := by tauto
      have tg : s.inHeightBand t := ⟨ht.1, (Nat.le_of_not_gt rt).trans_lt left.1.2⟩
      exact sep mt ⟨tg,fun h => ht.2 ⟨tg,h⟩⟩ left.2 tCovers.1 rCovers.2
    omega
  · omega

private theorem pair_spans (valid : s.Valid) :
    s.entry.left = s.entry.start ∧ s.entry.right = s.rightCut ∧
      s.emptyRun.left = s.leftCut ∧ s.emptyRun.right = s.rightCut ∧
      s.exit.left = s.leftCut ∧ s.exit.right = s.exit.finish := by
  have ⟨af,bf,cf⟩ := s.weak_bounds valid
  have ⟨aj,cj⟩ := s.connected valid
  have a : s.entry.start ≤ s.entry.finish := aj ▸ af.le
  have b : s.emptyRun.finish ≤ s.emptyRun.start := bf.le
  have c : s.exit.start ≤ s.exit.finish := cj ▸ cf.le
  exact ⟨min_eq_left a,(max_eq_right a).trans aj,min_eq_right b,max_eq_left b,
    (min_eq_left c).trans cj,max_eq_right c⟩

private theorem entry_low_endpoint (valid : s.Valid) :
    s.xMap s.entry s.entry.start = s.entry.start := by
  rw [s.upper_part valid.firstDown.not_gt, ite_eq_right (Nat.not_lt_of_ge (s.weak_bounds valid).1.le)]

private theorem exit_high_endpoint (valid : s.Valid) :
    s.xMap s.exit s.exit.finish = s.exit.finish+s.width := by
  rw [s.lower_part valid valid.secondDown,ite_eq_left (s.weak_bounds valid).2.2.le]

private theorem merged_span (valid : s.Valid) :
    s.merged.left = s.entry.start ∧ s.merged.right = s.exit.finish+s.width ∧
      s.merged.forward = true := by
  have ⟨a,_,c⟩ := s.weak_bounds valid
  have sEq := s.splitColumn_eq valid
  have ab : s.entry.start < s.exit.finish+s.width := by unfold splitColumn at sEq; omega
  simp [merged,Run.left, Run.right,Run.forward,s.entry_low_endpoint valid,s.exit_high_endpoint valid,
    min_eq_left ab.le,max_eq_right ab.le,ab]

private theorem xMap_left_or_right (valid : s.Valid) (r : Run) (x : Nat) :
    (s.xMap r x = x ∧ x ≤ s.rightCut) ∨ (s.xMap r x = x+s.width ∧ s.leftCut ≤ x) := by
  have cuts := (s.weak_bounds valid).2.1
  unfold xMap
  split_ifs with later
  · exact Or.inr ⟨rfl,by omega⟩
  · exact Or.inl ⟨rfl,by omega⟩

private theorem merged_covers (valid : s.Valid) (r : Run) (x : Nat) :
    s.merged.covers (s.xMap r x) =
      if s.xMap r x < s.splitColumn then s.entry.covers x else s.exit.covers x := by
  have ⟨_,ar,_,_,cl,_⟩ := s.pair_spans valid
  have ⟨left,right,_⟩ := s.merged_span valid
  have seam := s.splitColumn_eq valid
  have ⟨a,_,c⟩ := s.weak_bounds valid
  rcases s.xMap_left_or_right valid r x with ⟨eq,hi⟩ | ⟨eq,lo⟩
  · have near : s.xMap r x < s.splitColumn := by rw [eq]; unfold splitColumn; omega
    rw [ite_eq_left near]
    apply Bool.eq_iff_iff.mpr
    simp only [Run.covers,eq,ar,left,right,(s.pair_spans valid).1,Bool.and_eq_true,decide_eq_true_eq]
    unfold splitColumn at seam
    omega
  · have past : ¬ s.xMap r x < s.splitColumn := by rw [eq,seam]; omega
    rw [ite_eq_right past]
    apply Bool.eq_iff_iff.mpr
    simp only [Run.covers,eq,cl,left,right,(s.pair_spans valid).2.2.2.2.2,Bool.and_eq_true,decide_eq_true_eq]
    unfold splitColumn at seam
    omega

private theorem mark_outside_band (valid : s.Valid) {r : Run} (mem : r ∈ s.old) {m : Mark}
    (marked : m ∈ r.marks) (higher : s.emptyRun.height < r.height) :
    m.1 < s.leftCut ∨ s.rightCut < m.1 := by
  have ⟨_,_,left,right,_,_⟩ := s.pair_spans valid
  by_contra both
  have covers : s.emptyRun.covers m.1 = true := by
    simp only [Run.covers,left,right,Bool.and_eq_true,decide_eq_true_eq]
    omega
  have seen := match_of_matchingRays valid.runs.matched mem s.empty_mem marked higher covers
  rw [valid.emptyMarks] at seen
  contradiction

private theorem entry_mark_before (valid : s.Valid) {m : Mark} (marked : m ∈ s.entry.marks) :
    m.1 < s.leftCut := by
  have clear := s.mark_outside_band valid s.entry_mem marked valid.firstDown
  have span := s.entry.mark_inside (List.all_eq_true.mp valid.runs.ordered _ s.entry_mem) marked
  rw [(s.pair_spans valid).2.1] at span
  exact clear.resolve_right span.2.not_gt

private theorem lift_cover (r : Run) (x : Nat) :
    (s.lift r).covers (s.xMap r x) = r.covers x := by
  obtain ⟨low,high,_⟩ := s.lift_span r
  have mono := s.xMap_strict r
  simp only [Run.covers,low,high,mono.le_iff_le]

private theorem members {r : Run} (mem : r ∈ s.new) :
    (∃ p ∈ s.outside, r = s.lift p) ∨ r = s.merged := by
  simp only [new,outside,List.mem_append,List.mem_cons,List.mem_map] at *
  rcases mem with ⟨p,pm,rfl⟩ | rfl | ⟨p,pm,rfl⟩
  · exact Or.inl ⟨p,Or.inl pm,rfl⟩
  · exact Or.inr rfl
  · exact Or.inl ⟨p,Or.inr pm,rfl⟩

private inductive OwnerAt (x : Nat) : Run → Run → Prop where
  | lifted {p : Run} : p ∈ s.outside → OwnerAt x p (s.lift p)
  | entry : x < s.splitColumn → OwnerAt x s.entry s.merged
  | exit : s.splitColumn ≤ x → OwnerAt x s.exit s.merged

private theorem has_owner (x : Nat) {r : Run} (mem : r ∈ s.new) : ∃ p, s.OwnerAt x p r := by
  rcases s.members mem with ⟨p,pm,rfl⟩ | rfl
  · exact ⟨p,.lifted pm⟩
  · by_cases before : x < s.splitColumn
    · exact ⟨s.entry,.entry before⟩
    · exact ⟨s.exit,.exit (Nat.le_of_not_gt before)⟩

private theorem OwnerAt.oldMem {s : EastTurnPair} {x : Nat} {p r : Run} (own : s.OwnerAt x p r) :
    p ∈ s.old := by
  cases own with
  | lifted m => exact s.outside_mem m
  | entry => exact s.entry_mem
  | exit => exact s.exit_mem

private theorem OwnerAt.notEmptyHeight {s : EastTurnPair} {x : Nat} {p r : Run}
    (own : s.OwnerAt x p r) (valid : s.Valid) : p.height ≠ s.emptyRun.height := by
  cases own with
  | lifted m => exact (s.outside_height valid m).2.1
  | entry => exact valid.firstDown.ne.symm
  | exit => exact valid.secondDown.ne

private theorem OwnerAt.cover_eq {s : EastTurnPair} {p r t : Run} {x : Nat}
    (own : s.OwnerAt (s.xMap t x) p r) (valid : s.Valid) (same : s.xMap t x = s.xMap p x) :
    r.covers (s.xMap t x) = p.covers x := by
  cases own with
  | lifted m => rw [same,lift_cover]
  | entry h => rw [s.merged_covers valid t x,ite_eq_left h]
  | exit h => rw [s.merged_covers valid t x,ite_eq_right h.not_gt]

private theorem OwnerAt.cover_self {s : EastTurnPair} {p r : Run} {x : Nat}
    (own : s.OwnerAt (s.xMap p x) p r) (valid : s.Valid) (cover : p.covers x = true) :
    r.covers (s.xMap p x) = true := (own.cover_eq valid rfl).trans cover

private theorem OwnerAt.order {s : EastTurnPair} {p q r t : Run} {x : Nat}
    (ro : s.OwnerAt x p r) (target : s.OwnerAt x q t) (valid : s.Valid)
    (rCover : r.covers x = true) (tCover : t.covers x = true) :
    r.height < t.height ↔ p.height < q.height := by
  simp only [Run.covers,Bool.and_eq_true,decide_eq_true_eq] at rCover tCover
  cases ro <;> cases target
  case lifted.lifted => exact s.outside_order_at valid (by assumption) (by assumption) rCover tCover
  case lifted.entry => exact s.left_height valid (by assumption) (by assumption) rCover.1
  case lifted.exit => exact s.right_height valid (by assumption) (by assumption) rCover.2
  case entry.entry | exit.exit => simp
  case entry.exit | exit.entry => exact (by omega : False).elim
  case entry.lifted =>
    rename_i before mem
    have h := s.left_height valid mem before tCover.1
    have distinct := (s.outside_height valid mem).1
    have ne : s.yMap q ≠ s.entry.height := by unfold yMap; split_ifs <;> omega
    change s.entry.height < s.yMap q ↔ s.entry.height < q.height
    omega
  case exit.lifted =>
    rename_i after mem
    have h := s.right_height valid mem after tCover.2
    have distinct := (s.outside_height valid mem).2.2
    have entryDiff := (s.outside_height valid mem).1
    have ne : s.yMap q ≠ s.entry.height := by unfold yMap; split_ifs <;> omega
    change s.entry.height < s.yMap q ↔ s.exit.height < q.height
    omega

private theorem OwnerAt.read_mark {s : EastTurnPair} {p r : Run} {m : Mark}
    (own : s.OwnerAt (s.xMap p m.1) p r) (marked : m ∈ p.marks) :
    (s.xMap p m.1,m.2) ∈ r.marks := by
  cases own with
  | lifted => exact List.mem_map_of_mem marked
  | entry => exact List.mem_append_left _ (List.mem_map_of_mem marked)
  | exit => exact List.mem_append_right _ (List.mem_map_of_mem marked)

private theorem mark_cover {r : Run} (valid : s.Valid) (mem : r ∈ s.old) {m : Mark} (mark : m ∈ r.marks) :
    r.covers m.1 = true := by
  have inside := r.mark_inside (List.all_eq_true.mp valid.runs.ordered r mem) mark
  simp [Run.covers,inside.1.le,inside.2.le]

private theorem source_of_mark (valid : s.Valid) {r : Run} (rm : r ∈ s.new) {m : Mark} (mm : m ∈ r.marks) :
    ∃ p a, m = (s.xMap p a.1,a.2) ∧ a ∈ p.marks ∧ s.OwnerAt (s.xMap p a.1) p r := by
  rcases s.members rm with ⟨p,pm,rfl⟩ | rfl
  · change m ∈ p.marks.map (fun a => (s.xMap p a.1,a.2)) at mm
    obtain ⟨a, before, rfl⟩ := List.mem_map.mp mm
    exact ⟨p,a,rfl,before,.lifted pm⟩
  · change m ∈ s.entry.marks.map (fun a => (s.xMap s.entry a.1,a.2)) ++
      s.exit.marks.map (fun a => (s.xMap s.exit a.1,a.2)) at mm
    rcases List.mem_append.mp mm with before | after
    · obtain ⟨a, mark, rfl⟩ := List.mem_map.mp before
      have close := s.entry_mark_before valid mark
      have left := (s.weak_bounds valid).2.1
      have old := s.upper_part valid.firstDown.not_gt a.1
      refine ⟨s.entry,a,rfl,mark,.entry ?_⟩
      rw [old,ite_eq_right (by omega)]
      unfold splitColumn
      omega
    · obtain ⟨a, mark, rfl⟩ := List.mem_map.mp after
      have span := s.exit.mark_inside (List.all_eq_true.mp valid.runs.ordered _ s.exit_mem) mark
      rw [(s.pair_spans valid).2.2.2.2.1] at span
      refine ⟨s.exit,a,rfl,mark,.exit ?_⟩
      rw [s.lower_part valid valid.secondDown,ite_eq_left span.1.le,s.splitColumn_eq valid]
      omega

private theorem xMap_eq_for_ray_below (valid : s.Valid) {p r : Run} (mem : p ∈ s.old)
    {m : Mark} (mark : m ∈ p.marks) (notEmptyHeight : p.height ≠ s.emptyRun.height)
    (lower : r.height < p.height) : s.xMap p m.1 = s.xMap r m.1 := by
  by_cases bp : p.height < s.emptyRun.height
  · rw [s.lower_part valid bp, s.lower_part valid (lower.trans bp)]
  · have high : s.emptyRun.height < p.height := by omega
    obtain before | after := s.mark_outside_band valid mem mark high
    · have span := (s.weak_bounds valid).2.1
      simp [xMap, before.not_ge, (before.trans span).not_gt]
    · simp [xMap,after]

private theorem matched (valid : s.Valid) : matchingRays s.new = true := by
  simp only [matchingRays,List.all_eq_true]
  intro r rm m mm t tm
  split
  · rename_i h
    simp only [Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨p,a,rfl,am,owner⟩ := s.source_of_mark valid rm mm
    obtain ⟨q,target⟩ := s.has_owner (s.xMap p a.1) tm
    have pCover := s.mark_cover valid owner.oldMem am
    have below := (target.order owner valid h.2 (owner.cover_self valid pCover)).mp h.1
    have col := s.xMap_eq_for_ray_below valid owner.oldMem am (owner.notEmptyHeight valid) below
    have oldCover : q.covers a.1 = true := (target.cover_eq valid col).symm.trans h.2
    have has := match_of_matchingRays valid.runs.matched owner.oldMem target.oldMem am below oldCover
    rw [col] at target ⊢
    exact List.contains_iff_mem.mpr (target.read_mark has)
  · rfl

private theorem entry_exit_forward (valid : s.Valid) : s.exit.forward = true := by
  have h := (s.connected valid).2 ▸ (s.weak_bounds valid).2.2
  simpa [Run.forward] using h

private theorem xMap_same_side {r t : Run} {x : Nat}
    (same : r.height < s.emptyRun.height ↔ t.height < s.emptyRun.height) :
    s.xMap r x = s.xMap t x := by simp only [xMap,same]

private theorem xMap_outside {r t : Run} {x : Nat}
    (outside : x < s.leftCut ∨ s.rightCut < x) : s.xMap r x = s.xMap t x := by
  rcases outside with before | after
  · simp only [xMap, before.not_ge, false_and, or_false]
  · simp only [xMap, after, true_or, ite_true]

private theorem connector_side (valid : s.Valid) {r t : Run} (joined : joins s.old r t = true)
    (rNe : r.height ≠ s.emptyRun.height) (tNe : t.height ≠ s.emptyRun.height)
    (inside : s.leftCut ≤ r.finish ∧ r.finish ≤ s.rightCut) :
    r.height < s.emptyRun.height ↔ t.height < s.emptyRun.height := by
  have bSpan := s.pair_spans valid
  have covered : s.emptyRun.covers r.finish = true := by
    simp [Run.covers,bSpan.2.2.1,bSpan.2.2.2.1,inside.1,inside.2]
  simp only [joins,Bool.and_eq_true,List.all_eq_true, Bool.not_eq_true_eq_eq_false,
    Bool.and_eq_false_imp, decide_eq_true_eq] at joined
  by_cases split : min r.height t.height < s.emptyRun.height ∧ s.emptyRun.height < max r.height t.height
  · have clear := joined.2 _ s.empty_mem split
    rw [covered] at clear
    contradiction
  · simp only [min_lt_iff,lt_max_iff] at split
    omega

private theorem connector_columns (valid : s.Valid) {r t : Run} (joined : joins s.old r t = true)
    (rNe : r.height ≠ s.emptyRun.height) (tNe : t.height ≠ s.emptyRun.height) :
    s.xMap r r.finish = s.xMap t r.finish := by
  by_cases mid : s.leftCut ≤ r.finish ∧ r.finish ≤ s.rightCut
  · exact s.xMap_same_side (s.connector_side valid joined rNe tNe mid)
  · exact s.xMap_outside (by omega)

private theorem inherited_connector (valid : s.Valid) {p q r t : Run}
    (joined : joins s.old p q = true)
    (ro : s.OwnerAt (s.xMap p p.finish) p r) (to' : s.OwnerAt (s.xMap p p.finish) q t)
    (ends : r.finish = s.xMap p p.finish ∧ t.start = s.xMap q q.start)
    (directions : r.forward = p.forward ∧ t.forward = q.forward) :
    joins s.new r t = true ∧ (t.height < r.height ↔ q.height < p.height) := by
  have sameX := s.connector_columns valid joined (ro.notEmptyHeight valid) (to'.notEmptyHeight valid)
  have shared : p.finish = q.start := by
    simp only [joins,Bool.and_eq_true,beq_iff_eq] at joined
    exact joined.1.1
  have leR : r.covers (s.xMap p p.finish) = true := by
    rw [← ends.1]
    simp [Run.covers,Run.left,Run.right]
  have leT : t.covers (s.xMap p p.finish) = true := by
    rw [sameX,shared,← ends.2]
    simp [Run.covers,Run.left,Run.right]
  refine ⟨?_,to'.order ro valid leT leR⟩
  simp only [joins,Bool.and_eq_true,beq_iff_eq,bne_iff_ne,List.all_eq_true,
    Bool.not_eq_true_eq_eq_false,Bool.and_eq_false_imp,decide_eq_true_eq] at joined ⊢
  refine ⟨⟨by rw [ends.1,ends.2,← shared,sameX], by rw [directions.1,directions.2]; exact joined.1.2⟩,?_⟩
  intro c cm heights
  rw [ends.1,Bool.eq_false_iff]
  intro cover
  obtain ⟨a,ow⟩ := s.has_owner (s.xMap p p.finish) cm
  have left := ro.order ow valid leR cover
  have right := to'.order ow valid leT cover
  have left' := ow.order ro valid cover leR
  have right' := ow.order to' valid cover leT
  have spans : min p.height q.height < a.height ∧ a.height < max p.height q.height := by
    simpa only [min_lt_iff,lt_max_iff,left,right,left',right'] using heights
  have col : s.xMap p p.finish = s.xMap a p.finish := by
    by_cases mid : s.leftCut ≤ p.finish ∧ p.finish ≤ s.rightCut
    · have side : p.height < s.emptyRun.height ↔ q.height < s.emptyRun.height :=
        s.connector_side valid (by
          simpa only [joins,Bool.and_eq_true,beq_iff_eq,bne_iff_ne,List.all_eq_true,
            Bool.not_eq_true_eq_eq_false,Bool.and_eq_false_imp,decide_eq_true_eq] using joined)
          (ro.notEmptyHeight valid) (to'.notEmptyHeight valid) mid
      have ne := ro.notEmptyHeight valid
      have ne' := to'.notEmptyHeight valid
      simp only [min_lt_iff,lt_max_iff] at spans
      exact s.xMap_same_side (by omega)
    · exact s.xMap_outside (by omega)
  exact Bool.noConfusion ((joined.2 a ow.oldMem spans).symm.trans ((ow.cover_eq valid col).symm.trans cover))

private theorem lift_joins (valid : s.Valid) {r t : Run} (rm : r ∈ s.outside) (tm : t ∈ s.outside)
    (joined : joins s.old r t = true) :
    joins s.new (s.lift r) (s.lift t) = true ∧ ((s.lift t).height < (s.lift r).height ↔ t.height < r.height) :=
  s.inherited_connector valid joined (.lifted rm) (.lifted tm) ⟨rfl,rfl⟩ ⟨(s.lift_span r).2.2,(s.lift_span t).2.2⟩

private theorem entry_joins (valid : s.Valid) {r : Run} (rm : r ∈ s.outside)
    (joined : joins s.old r s.entry = true) :
    joins s.new (s.lift r) s.merged = true ∧ (s.merged.height < (s.lift r).height ↔ s.entry.height < r.height) := by
  have col := s.connector_columns valid joined (s.outside_height valid rm).2.1 valid.firstDown.ne.symm
  have eq : r.finish = s.entry.start := by simp only [joins,Bool.and_eq_true,beq_iff_eq] at joined; exact joined.1.1
  have before : s.xMap r r.finish < s.splitColumn := by
    rw [col,eq,s.entry_low_endpoint valid]
    have lt := (s.weak_bounds valid).1
    unfold splitColumn
    omega
  exact s.inherited_connector valid joined (.lifted rm) (.entry before)
    ⟨rfl,rfl⟩ ⟨(s.lift_span r).2.2,(s.merged_span valid).2.2.trans valid.forward.symm⟩

private theorem exit_joins (valid : s.Valid) {r : Run} (rm : r ∈ s.outside)
    (joined : joins s.old s.exit r = true) :
    joins s.new s.merged (s.lift r) = true ∧ ((s.lift r).height < s.merged.height ↔ r.height < s.exit.height) := by
  have after : s.splitColumn ≤ s.xMap s.exit s.exit.finish := by
    rw [s.splitColumn_eq valid, s.exit_high_endpoint valid]
    have lt := (s.weak_bounds valid).2.2
    omega
  exact s.inherited_connector valid joined (.exit after) (.lifted rm)
    ⟨rfl,rfl⟩ ⟨(s.merged_span valid).2.2.trans (s.entry_exit_forward valid).symm,(s.lift_span r).2.2⟩

private def adjacentPairs {α : Type} (xs : List α) := xs.zip xs.tail

private theorem adjacent_split {α : Type} (before after : List α) (a : α) :
    adjacentPairs (before ++ a :: after) =
      adjacentPairs (before ++ [a]) ++ adjacentPairs (a :: after) := by
  induction before with
  | nil => rfl
  | cons b before ih =>
    cases before <;> simp_all [adjacentPairs]

private theorem adjacent_map {α β : Type} (f : α → β) (xs : List α) :
    adjacentPairs (xs.map f) = (adjacentPairs xs).map (Prod.map f f) := by
  simp [adjacentPairs,← List.map_tail,List.zip_map]

private theorem adjacent_preceding {α : Type} {before : List α} {a r t : α}
    (h : (r,t) ∈ adjacentPairs (before ++ [a])) : r ∈ before := by
  induction before with
  | nil => simp [adjacentPairs] at h
  | cons b before ih =>
    cases before <;> simp_all [adjacentPairs]
    exact h.elim (fun eq => Or.inl eq.1) (fun rem => Or.inr (ih rem))

private def prefixImage (r : Run) : Run := if r = s.entry then s.merged else s.lift r

private def suffixImage (r : Run) : Run := if r = s.exit then s.merged else s.lift r

private theorem prefix_map (valid : s.Valid) : s.before.map s.lift ++ [s.merged] = (s.before ++ [s.entry]).map
    s.prefixImage := by
  simp only [prefixImage,List.map_append,List.map_cons,List.map_nil,ite_true]
  congr 1
  apply List.map_congr_left
  intro r rm
  have ne := (s.outside_height valid (List.mem_append_left s.after rm)).1
  exact (ite_eq_right (fun same => ne (congrArg Run.height same))).symm

private theorem suffix_map (valid : s.Valid) : s.merged :: s.after.map s.lift = (s.exit :: s.after).map
    s.suffixImage := by
  simp only [suffixImage,List.map_cons,ite_true]
  congr 1
  apply List.map_congr_left
  intro r rm
  have ne := (s.outside_height valid (List.mem_append_right s.before rm)).2.2
  exact (ite_eq_right (fun same => ne (congrArg Run.height same))).symm

private theorem prefix_connector (valid : s.Valid) {p q : Run}
    (mem : (p,q) ∈ adjacentPairs (s.before ++ [s.entry])) :
    joins s.new (s.prefixImage p) (s.prefixImage q) = true ∧
      ((s.prefixImage q).height < (s.prefixImage p).height ↔ q.height < p.height) := by
  have pm := List.mem_append_left s.after (adjacent_preceding mem)
  have pne := (s.outside_height valid pm).1
  have mp : p ≠ s.entry := fun eq => pne (congrArg Run.height eq)
  have joined := valid.path.connectors p q
    (show (p,q) ∈ adjacentPairs s.old by
      rw [old,adjacent_split]
      exact List.mem_append_left _ mem)
  by_cases last : q = s.entry
  · subst q
    simpa only [prefixImage, mp, ite_false,ite_true] using s.entry_joins valid pm joined
  · have qm := List.mem_append_left s.after
      ((List.mem_append.mp (List.mem_of_mem_tail (List.of_mem_zip mem).2)).resolve_right
        (fun single => last (List.mem_singleton.mp single)))
    simpa only [prefixImage, mp, last,ite_false] using s.lift_joins valid pm qm joined

private theorem suffix_connector (valid : s.Valid) {p q : Run}
    (mem : (p,q) ∈ adjacentPairs (s.exit :: s.after)) :
    joins s.new (s.suffixImage p) (s.suffixImage q) = true ∧
      ((s.suffixImage q).height < (s.suffixImage p).height ↔ q.height < p.height) := by
  have qm := List.mem_append_right s.before (List.of_mem_zip mem).2
  have qne := (s.outside_height valid qm).2.2
  have mq : q ≠ s.exit := fun eq => qne (congrArg Run.height eq)
  have joined := valid.path.connectors p q
    (show (p,q) ∈ adjacentPairs s.old by
      have shape : s.old = (s.before ++ [s.entry,s.emptyRun]) ++ s.exit :: s.after := by
        simp [old,List.append_assoc]
      rw [shape,adjacent_split]
      exact List.mem_append_right _ mem)
  by_cases first : p = s.exit
  · subst p
    simpa only [suffixImage, mq, ite_false,ite_true] using s.exit_joins valid qm joined
  · have pm := List.mem_append_right s.before ((List.mem_cons.mp (List.of_mem_zip mem).1).resolve_left first)
    simpa only [suffixImage, mq, first,ite_false] using s.lift_joins valid pm qm joined

private theorem connectors (valid : s.Valid) :
    ∀ r t, (r,t) ∈ adjacentPairs s.new → joins s.new r t = true := by
  intro r t adj
  rw [new,adjacent_split,s.prefix_map valid,s.suffix_map valid,adjacent_map,adjacent_map] at adj
  rcases List.mem_append.mp adj with pre | post
  · obtain ⟨⟨p,q⟩,mem,eq⟩ := List.mem_map.mp pre
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    exact (s.prefix_connector valid mem).1
  · obtain ⟨⟨p,q⟩,mem,eq⟩ := List.mem_map.mp post
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    exact (s.suffix_connector valid mem).1

private theorem xMap_cross_injective (valid : s.Valid) {r t : Run} {x y : Nat}
    (eq : s.xMap r x = s.xMap t y) : x = y := by
  have seam := s.splitColumn_eq valid
  unfold splitColumn at seam
  rcases s.xMap_left_or_right valid r x with ⟨xr,hi⟩ | ⟨xr,lo⟩ <;>
    rcases s.xMap_left_or_right valid t y with ⟨yr,hi'⟩ | ⟨yr,lo'⟩ <;> omega

private def stationPairs : List (Nat × Nat) :=
  (s.before.headD s.entry |> fun r => (r.start,s.xMap r r.start)) ::
    (s.before.map (fun r => (r.finish,s.xMap r r.finish)) ++
      (s.exit.finish,s.xMap s.exit s.exit.finish) :: s.after.map (fun r => (r.finish,s.xMap r r.finish)))

private theorem stationPairs_fst : (s.stationPairs.map Prod.fst).Sublist (stationAbscissas s.old) := by
  have head : (s.old.head?.map Run.start).toList = [(s.before.headD s.entry).start] := by
    cases before : s.before <;> simp [old,before]
  rw [stationAbscissas,head]
  simp only [stationPairs, List.map_cons, List.map_append, List.map_map, Function.comp_def,
    List.singleton_append,old]
  apply List.Sublist.cons_cons
  apply List.Sublist.append (List.Sublist.refl _)
  exact List.Sublist.cons _ (List.Sublist.cons _ (List.Sublist.refl _))

private theorem stationPairs_snd : s.stationPairs.map Prod.snd = stationAbscissas s.new := by
  have head : (s.new.head?.map Run.start).toList =
      [s.xMap (s.before.headD s.entry) (s.before.headD s.entry).start] := by
    cases before : s.before <;> simp [new,before,lift,Run.reindex,merged]
  rw [stationAbscissas,head]
  simp [stationPairs, new, lift, Run.reindex, merged,List.map_map,Function.comp_def]

private theorem stationPairs_x {p : Nat × Nat} (mem : p ∈ s.stationPairs) :
    ∃ r, p.2 = s.xMap r p.1 := by
  simp only [stationPairs,List.mem_cons,List.mem_append,List.mem_map] at mem
  rcases mem with rfl | ⟨r,_,rfl⟩ | rfl | ⟨r,_,rfl⟩
  · exact ⟨s.before.headD s.entry,rfl⟩
  · exact ⟨r,rfl⟩
  · exact ⟨s.exit,rfl⟩
  · exact ⟨r,rfl⟩

private theorem connections (valid : s.Valid) : RunConnections s.new := by
  refine ⟨?_,s.connectors valid,?_⟩
  · rw [← s.stationPairs_snd]
    have nodup := valid.path.stations.sublist s.stationPairs_fst
    rw [List.Nodup, List.pairwise_map] at nodup ⊢
    apply nodup.imp_of_mem
    intro a b am bm ne eq
    obtain ⟨r, ar⟩ := s.stationPairs_x am
    obtain ⟨t, bt⟩ := s.stationPairs_x bm
    rw [ar,bt] at eq
    exact ne (s.xMap_cross_injective valid eq)
  · intro r rm m mm station
    obtain ⟨p,a,rfl,mark,owner⟩ := s.source_of_mark valid rm mm
    rw [← s.stationPairs_snd] at station
    obtain ⟨b,bm,eq⟩ := List.mem_map.mp station
    obtain ⟨t,bt⟩ := s.stationPairs_x bm
    rw [bt] at eq
    have same := s.xMap_cross_injective valid eq
    have belongs := s.stationPairs_fst.subset (List.mem_map_of_mem (f := Prod.fst) bm)
    exact valid.path.marks p owner.oldMem a mark (same ▸ belongs)

private theorem ordered (valid : s.Valid) : s.new.all Run.wellOrdered = true := by
  apply List.all_eq_true.mpr
  intro r rm
  rcases s.members rm with ⟨p,pm,rfl⟩ | rfl
  · exact s.lift_ordered valid (s.outside_mem pm)
  let l := s.lift s.entry
  let u := s.lift s.exit
  let lp := l.start :: l.marks.map Prod.fst
  let up := u.marks.map Prod.fst ++ [u.finish]
  have lDir : l.forward = true := (s.lift_span s.entry).2.2.trans valid.forward
  have uDir : u.forward = true := (s.lift_span s.exit).2.2.trans (s.entry_exit_forward valid)
  have lOrder := s.lift_ordered valid s.entry_mem
  have uOrder := s.lift_ordered valid s.exit_mem
  have lIn (p : Nat) (h : p ∈ lp) : p ∈ l.points := by
    change p ∈ lp ++ [l.finish]
    exact List.mem_append_left _ h
  have uIn (p : Nat) (h : p ∈ up) : p ∈ u.points := List.mem_cons_of_mem _ h
  have bound : l.right < u.left := by
    rw [(s.lift_span _).2.1,(s.lift_span _).1,(s.pair_spans valid).2.1,(s.pair_spans valid).2.2.2.2.1]
    rw [s.upper_part valid.firstDown.not_gt,s.lower_part valid valid.secondDown,ite_eq_right (Nat.lt_irrefl _),
      ite_eq_left le_rfl,← s.splitColumn_eq valid]
    exact Nat.lt_succ_self _
  have lPair : lp.Pairwise (· < ·) := by
    have sorted := l.pointsLeftToRight_increasing lOrder
    rw [Run.pointsLeftToRight,ite_eq_left lDir] at sorted
    exact sorted.sublist (List.sublist_append_left _ _)
  have uPair : up.Pairwise (· < ·) := by
    have sorted := u.pointsLeftToRight_increasing uOrder
    rw [Run.pointsLeftToRight,ite_eq_left uDir] at sorted
    exact sorted.sublist (List.sublist_cons_self _ _)
  have all : s.merged.points.Pairwise (· < ·) := by
    have eq : s.merged.points = lp ++ up := by
      simp [merged,lp,up,l,u,lift,Run.reindex,Run.points,List.map_map,Function.comp_def,List.append_assoc]
      rfl
    rw [eq,List.pairwise_append]
    exact ⟨lPair,uPair,fun a am b bm =>
      (((l.point_between_edges lOrder (lIn a am)).2.trans_lt bound).trans_le
        (u.point_between_edges uOrder (uIn b bm)).1)⟩
  apply List.all_eq_true.mpr
  intro a adj
  have lt := rel_of_adjacent all adj
  simpa only [(s.merged_span valid).2.2,ite_true,decide_eq_true_eq] using lt

private theorem heights (valid : s.Valid) : (s.new.map Run.height).Nodup := by
  have kept : s.outside.Sublist s.old := by
    unfold outside old
    apply List.Sublist.append (List.Sublist.refl _)
    exact .cons _ (.cons _ (.cons _ (.refl _)))
  have oldDistinct := valid.runs.heights.sublist (kept.map Run.height)
  have inject {p q : Run} (eq : s.yMap p = s.yMap q) : p.height = q.height := by
    have loP := fun h : s.inHeightBand p => h.2
    have loQ := fun h : s.inHeightBand q => h.2
    have ec := valid.secondDown.trans valid.firstDown
    unfold yMap at eq
    split_ifs at eq with hp hq hq <;> try omega
    all_goals
      first
      | have below : q.height ≤ s.entry.height := by
          by_contra big
          have above : s.entry.height < q.height := by omega
          have high : s.exit.height < q.height := ec.trans above
          exact hq ⟨high,fun h => above.not_gt h.1.2⟩
        omega
      | have below : p.height ≤ s.entry.height := by
          by_contra big
          have above : s.entry.height < p.height := by omega
          have high : s.exit.height < p.height := ec.trans above
          exact hp ⟨high,fun h => above.not_gt h.1.2⟩
        omega
  have nd : (s.outside.map s.yMap).Nodup := by
    rw [List.Nodup,List.pairwise_map] at oldDistinct ⊢
    exact oldDistinct.imp (fun h e => h (inject e))
  have missing : s.entry.height ∉ s.outside.map s.yMap := by
    intro hit
    obtain ⟨r,rm,eq⟩ := List.mem_map.mp hit
    have distinct := (s.outside_height valid rm).1
    unfold yMap at eq
    split_ifs at eq <;> omega
  have rearrange : (s.new.map Run.height).Perm (s.entry.height :: s.outside.map s.yMap) := by
    unfold new outside
    simp only [List.map_append,List.map_cons,List.map_map]
    change List.Perm (_ ++ s.entry.height :: _) _
    exact List.perm_middle (a := s.entry.height) (l₁ := s.before.map s.yMap) (l₂ := s.after.map s.yMap)
  exact rearrange.nodup_iff.mpr (List.nodup_cons.mpr ⟨missing,nd⟩)

private def Exterior (s : EastTurnPair) (x : Nat) : Prop := x < s.leftCut ∨ s.rightCut < x
private def Unit (r : Run) (x : Nat) : Prop := r.left ≤ x ∧ x < r.right

private theorem OwnerAt.unit_eq {s : EastTurnPair} {p r t : Run} {x : Nat}
    (own : s.OwnerAt (s.xMap t x) p r) (valid : s.Valid) (same : s.xMap t x = s.xMap p x)
    (past : x ≠ s.rightCut ∨ s.splitColumn ≤ s.xMap t x) :
    Unit r (s.xMap t x) ↔ Unit p x := by
  cases own with
  | lifted m =>
    have ⟨lo,hi,_⟩ := s.lift_span p
    have mono := s.xMap_strict p
    simp only [same,Unit,lo,hi,mono.le_iff_le,mono.lt_iff_lt]
  | entry h =>
    have ⟨l,u,_⟩ := s.merged_span valid
    have ea := (s.pair_spans valid).1
    have eb := (s.pair_spans valid).2.1
    have ⟨_,_,ce⟩ := s.weak_bounds valid
    have seam := s.splitColumn_eq valid
    have notShift : s.xMap t x = x ∧ x ≤ s.rightCut := by
      rcases s.xMap_left_or_right valid t x with ordinary | ⟨eq,lo⟩
      · exact ordinary
      · omega
    simp only [Unit,l,u,ea,eb,notShift.1]
    have ne : x ≠ s.rightCut := past.resolve_right h.not_ge
    unfold splitColumn at seam h
    omega
  | exit h =>
    have ⟨l,u,_⟩ := s.merged_span valid
    have ca := (s.pair_spans valid).2.2.2.2.1
    have cb := (s.pair_spans valid).2.2.2.2.2
    have ea := (s.weak_bounds valid).1
    have seam := s.splitColumn_eq valid
    have shifted : s.xMap t x = x+s.width ∧ s.leftCut ≤ x := by
      rcases s.xMap_left_or_right valid t x with ⟨eq,hi⟩ | other
      · unfold splitColumn at h; omega
      · exact other
    simp only [Unit,l,u,ca,cb,shifted.1]
    unfold splitColumn at seam
    omega

private theorem agreeing_map (valid : s.Valid) {r t : Run} {x : Nat}
    (region : s.Exterior x ∨ (r.height < s.emptyRun.height ∧ t.height < s.emptyRun.height)) :
    s.xMap r x = s.xMap t x := by
  rcases region with outside | ⟨low,low'⟩
  · exact s.xMap_outside outside
  · rw [s.lower_part valid low,s.lower_part valid low']

private theorem owner_at_sample (valid : s.Valid) {p q : Run} (mem : q ∈ s.old) {x : Nat}
    (region : s.Exterior x ∨ (p.height < s.emptyRun.height ∧ q.height < s.emptyRun.height))
    (covered : q.covers x = true) :
    ∃ t, s.OwnerAt (s.xMap p x) q t ∧ t.covers (s.xMap p x) = true := by
  have same := s.agreeing_map valid region
  have one : ∃ t, s.OwnerAt (s.xMap p x) q t := by
    simp only [old,List.mem_append,List.mem_cons] at mem
    rcases mem with before | rfl | rfl | rfl | after
    · exact ⟨_,.lifted (List.mem_append_left _ before)⟩
    · have extent := (s.pair_spans valid).2.1
      have xbound : x ≤ s.rightCut := by
        simpa only [Run.covers,extent,Bool.and_eq_true,decide_eq_true_eq] using (Bool.and_eq_true_iff.mp covered).2
      have maps := s.upper_part valid.firstDown.not_gt x
      refine ⟨s.merged,.entry ?_⟩
      rw [same, maps, ite_eq_right (Nat.not_lt_of_ge xbound)]
      exact xbound.trans_lt (Nat.lt_succ_self _)
    · simp only [Run.covers,(s.pair_spans valid).2.2.1,(s.pair_spans valid).2.2.2.1,
        Bool.and_eq_true,decide_eq_true_eq] at covered
      exfalso
      rcases region with outside | low
      · change x < s.leftCut ∨ s.rightCut < x at outside
        omega
      · exact (Nat.lt_irrefl _ low.2)
    · have extent := (s.pair_spans valid).2.2.2.2.1
      have xbound : s.leftCut ≤ x := by
        simpa only [Run.covers,extent,Bool.and_eq_true,decide_eq_true_eq] using (Bool.and_eq_true_iff.mp covered).1
      refine ⟨s.merged,.exit ?_⟩
      rw [same,s.lower_part valid valid.secondDown,ite_eq_left xbound,s.splitColumn_eq valid]
      omega
    · exact ⟨_,.lifted (List.mem_append_right _ after)⟩
  obtain ⟨t, own⟩ := one
  exact ⟨t, own, (own.cover_eq valid same).trans covered⟩

private theorem visible_ordinary (valid : s.Valid) {p q r t : Run} {x : Nat}
    (ro : s.OwnerAt (s.xMap p x) p r) (target : s.OwnerAt (s.xMap p x) q t)
    (oldCover : p.covers x = true) (upperCover : t.covers (s.xMap p x) = true)
    (region : s.Exterior x ∨ (p.height < s.emptyRun.height ∧ q.height < s.emptyRun.height)) :
    visible s.new r t (s.xMap p x) = visible s.old p q x := by
  have rCover := ro.cover_self valid oldCover
  have xEq := s.agreeing_map valid region
  have qCover := (target.cover_eq valid xEq).symm.trans upperCover
  have lower := ro.order target valid rCover upperCover
  apply Bool.eq_iff_iff.mpr
  simp only [visible,Bool.and_eq_true,decide_eq_true_eq,upperCover,qCover,and_true,Bool.not_eq_true',List.any_eq_false,lower]
  constructor
  · rintro ⟨lt,clear⟩
    refine ⟨lt,?_⟩
    rintro b bm ⟨⟨lo,hi⟩,cover⟩
    have left : s.Exterior x ∨ (p.height < s.emptyRun.height ∧ b.height < s.emptyRun.height) :=
      region.imp_right (fun both => ⟨both.1,hi.trans both.2⟩)
    obtain ⟨c, oc, touch⟩ := s.owner_at_sample valid bm left cover
    have present : c ∈ s.new := by
      cases oc with
      | lifted hm =>
        rcases List.mem_append.mp hm with pre | post
        · exact List.mem_append_left _ (List.mem_map_of_mem pre)
        · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_map_of_mem post))
      | entry | exit => simp [new]
    exact clear c present ⟨⟨(ro.order oc valid rCover touch).mpr lo,
      (oc.order target valid touch upperCover).mpr hi⟩,touch⟩
  · rintro ⟨lt,clear⟩
    refine ⟨lt,?_⟩
    rintro c cm ⟨⟨lo,hi⟩,touch⟩
    obtain ⟨b, oc⟩ := s.has_owner (s.xMap p x) cm
    have oldHi := (oc.order target valid touch upperCover).mp hi
    have oldLo := (ro.order oc valid rCover touch).mp lo
    have left : s.Exterior x ∨ (p.height < s.emptyRun.height ∧ b.height < s.emptyRun.height) :=
      region.imp_right (fun both => ⟨both.1,oldHi.trans both.2⟩)
    exact clear b oc.oldMem ⟨⟨oldLo,oldHi⟩,(oc.cover_eq valid (s.agreeing_map valid left)).symm.trans touch⟩

private theorem OwnerAt.newMem {s : EastTurnPair} {x : Nat} {p r : Run} (own : s.OwnerAt x p r) :
    r ∈ s.new := by
  cases own with
  | lifted hm =>
    rcases List.mem_append.mp hm with pre | post
    · exact List.mem_append_left _ (List.mem_map_of_mem pre)
    · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_map_of_mem post))
  | entry | exit => simp [new]

private theorem covered_sample (valid : s.Valid) {p r : Run} {x : Nat}
    (admissible : x ≠ s.rightCut ∨ p.height < s.emptyRun.height)
    (own : s.OwnerAt (s.xMap p x) p r) (inNew : Unit r (s.xMap p x))
    (lower : ∃ t ∈ s.new, t.height < r.height ∧ Unit t (s.xMap p x)) :
    ∃ q ∈ s.old, q.height < p.height ∧ Unit q x := by
  by_cases masked : s.emptyRun.height < p.height ∧ s.leftCut ≤ x ∧ x < s.rightCut
  · exact ⟨s.emptyRun,s.empty_mem,masked.1,by
      simpa only [Unit,(s.pair_spans valid).2.2.1,(s.pair_spans valid).2.2.2.1] using masked.2⟩
  obtain ⟨t,tm,below,unit⟩ := lower
  have topCover : r.covers (s.xMap p x) = true := by simp [Run.covers,inNew.1,inNew.2.le]
  have lowerCover : t.covers (s.xMap p x) = true := by simp [Run.covers,unit.1,unit.2.le]
  obtain ⟨q, source⟩ := s.has_owner (s.xMap p x) tm
  have lower := (source.order own valid lowerCover topCover).mp below
  have same : s.xMap p x = s.xMap q x := by
    by_cases small : p.height < s.emptyRun.height
    · exact s.agreeing_map valid (Or.inr ⟨small,lower.trans small⟩)
    · have diff := own.notEmptyHeight valid
      have notAtEnd := admissible.resolve_right small
      have outside : x < s.leftCut ∨ s.rightCut < x := by omega
      rcases outside with l | r
      · exact s.xMap_outside (Or.inl l)
      · exact s.xMap_outside (Or.inr (by omega))
  have past : x ≠ s.rightCut ∨ s.splitColumn ≤ s.xMap p x := by
    by_cases ne : x ≠ s.rightCut
    · exact Or.inl ne
    · have low := admissible.resolve_left ne
      have cuts := (s.weak_bounds valid).2.1
      have le : s.leftCut ≤ x := by omega
      rw [s.lower_part valid low,ite_eq_left le,s.splitColumn_eq valid]
      exact Or.inr (by omega)
  exact ⟨q,source.oldMem,lower,(source.unit_eq valid same past).mp unit⟩

private def Roof (r : Run) : Prop :=
  s.emptyRun.height < r.height ∧ r.left ≤ s.rightCut ∧ s.rightCut < r.right

private def Collector (r : Run) : Prop :=
  s.Roof r ∧ ∀ t ∈ s.outside, s.Roof t → r.height ≤ t.height

private theorem roof_cover (valid : s.Valid) {r : Run} (high : s.emptyRun.height < r.height)
    {x : Nat} (lo : s.leftCut ≤ x) (hi : x ≤ s.rightCut) :
    (s.lift r).covers (x+s.width) = true ↔ s.Roof r := by
  have ⟨left,right,_⟩ := s.lift_span r
  have seam := s.splitColumn_eq valid
  simp only [Run.covers,left,right,s.upper_part high.not_gt,Roof,high,Bool.and_eq_true,decide_eq_true_eq,
    true_and]
  unfold splitColumn at seam
  split_ifs <;> omega

private theorem roof_unit (valid : s.Valid) {r : Run} (high : s.emptyRun.height < r.height)
    {x : Nat} (lo : s.leftCut ≤ x) (hi : x ≤ s.rightCut) :
    Unit (s.lift r) (x+s.width) ↔ s.Roof r := by
  have ⟨left,right,_⟩ := s.lift_span r
  have seam := s.splitColumn_eq valid
  unfold splitColumn at seam
  simp only [Unit,left,right,s.upper_part high.not_gt,Roof,high,true_and]
  split_ifs <;> omega

private theorem roof_above_entry (valid : s.Valid) {r : Run} (mem : r ∈ s.outside)
    (roof : s.Roof r) : s.entry.height < r.height := by
  have ne := (s.outside_height valid mem).1
  by_contra hi
  have low := valid.secondDown.trans roof.1
  have between : s.inHeightBand r := ⟨low,by omega⟩
  have clear := s.outside_clear valid mem between
  simp [splitAt,roof.1.not_gt,Run.covers,roof.2.1,roof.2.2.le] at clear

private theorem cover_of_high_owner (valid : s.Valid) {q t : Run} {x : Nat}
    (own : s.OwnerAt (x+s.width) q t) (hi : s.emptyRun.height < q.height)
    (left : s.leftCut ≤ x) (right : x ≤ s.rightCut) (covered : t.covers (x+s.width) = true) :
    q ∈ s.outside ∧ s.Roof q ∧ t = s.lift q := by
  cases own with
  | lifted mem => exact ⟨mem,(s.roof_cover valid hi left right).mp covered,rfl⟩
  | entry before =>
    have seam := s.splitColumn_eq valid
    omega
  | exit after => exact (valid.secondDown.not_gt hi).elim

private theorem visible_collected (valid : s.Valid) {p r q : Run} {x : Nat}
    (source : s.OwnerAt (x+s.width) p r) (pLow : p.height < s.emptyRun.height) (pCover : p.covers x = true)
    (left : s.leftCut ≤ x) (right : x ≤ s.rightCut)
    (qm : q ∈ s.outside) (qHigh : s.emptyRun.height < q.height) :
    visible s.new r (s.lift q) (x+s.width) = true ↔
      s.Collector q ∧ visible s.old p s.emptyRun x = true := by
  have xp := s.lower_part valid pLow x
  rw [ite_eq_left left] at xp
  have src : s.OwnerAt (s.xMap p x) p r := xp.symm ▸ source
  have rCover : r.covers (x+s.width) = true := xp ▸ src.cover_self valid pCover
  have oldTop : s.emptyRun.covers x = true := by
    simp [Run.covers,(s.pair_spans valid).2.2.1,(s.pair_spans valid).2.2.2.1,left,right]
  have sourceFloors (b : Run) (bm : b ∈ s.old) (below : b.height < s.emptyRun.height)
      (covers : b.covers x = true) :
      ∃ c, s.OwnerAt (x+s.width) b c ∧ c.covers (x+s.width) = true := by
    obtain ⟨c,owner,cover⟩ := s.owner_at_sample valid bm (Or.inr ⟨pLow,below⟩) covers
    rw [xp] at owner cover
    exact ⟨c,owner,cover⟩
  simp only [visible,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true',List.any_eq_false,
    pLow,oldTop,true_and,s.roof_cover valid qHigh left right]
  constructor
  · rintro ⟨⟨pBelow,roof⟩,clear⟩
    have qOwner : s.OwnerAt (x+s.width) q (s.lift q) := .lifted qm
    have qCover := (s.roof_cover valid qHigh left right).mpr roof
    refine ⟨⟨roof,?_⟩,?_⟩
    · intro b bm br
      by_contra n
      have below := Nat.lt_of_not_ge n
      have bCover := (s.roof_cover valid br.1 left right).mpr br
      have bo : s.OwnerAt (x+s.width) b (s.lift b) := .lifted bm
      have pOld := pLow.trans br.1
      have pb := (source.order bo valid rCover bCover).mpr pOld
      have bq := (bo.order qOwner valid bCover qCover).mpr below
      have present := bo.newMem
      exact clear (s.lift b) present ⟨⟨pb,bq⟩,bCover⟩
    · rintro b bm ⟨⟨lo,hi⟩,cover⟩
      obtain ⟨c,bo,touch⟩ := sourceFloors b bm hi cover
      have bq := hi.trans qHigh
      exact clear c bo.newMem ⟨⟨(source.order bo valid rCover touch).mpr lo,
        (bo.order qOwner valid touch qCover).mpr bq⟩,touch⟩
  · rintro ⟨⟨roof,lowest⟩,clear⟩
    have target : s.OwnerAt (x+s.width) q (s.lift q) := .lifted qm
    have qCover := (s.roof_cover valid qHigh left right).mpr roof
    refine ⟨⟨(source.order target valid rCover qCover).mpr (pLow.trans qHigh),roof⟩,?_⟩
    rintro c cm ⟨⟨lo,hi⟩,touch⟩
    obtain ⟨b,bo⟩ := s.has_owner (x+s.width) cm
    have pb := (source.order bo valid rCover touch).mp lo
    have bq := (bo.order target valid touch qCover).mp hi
    by_cases low : b.height < s.emptyRun.height
    · have agree := s.agreeing_map valid (Or.inr ⟨pLow,low⟩) (x := x)
      rw [← xp] at bo touch
      have oldCover := (bo.cover_eq valid agree).symm.trans touch
      exact clear b bo.oldMem ⟨⟨pb,low⟩,oldCover⟩
    · have distinct := bo.notEmptyHeight valid
      have high : s.emptyRun.height < b.height := by omega
      obtain ⟨bm,isRoof,_⟩ := s.cover_of_high_owner valid bo high left right touch
      exact bq.not_ge (lowest b bm isRoof)

private def imageRun (r : Run) : Run :=
  if r = s.entry ∨ r = s.exit then s.merged else s.lift r

private def imageMark (r : Run) (m : Mark) : Mark := (s.xMap r m.1,m.2)

private theorem image_of_outside {r : Run} (valid : s.Valid) (mem : r ∈ s.outside) :
    s.imageRun r = s.lift r := by
  have ne := s.outside_height valid mem
  simp [imageRun, show r ≠ s.entry from fun same => ne.1 (congrArg Run.height same),
    show r ≠ s.exit from fun same => ne.2.2 (congrArg Run.height same)]

private theorem owner_of_old_mark (valid : s.Valid) {p : Run} (mem : p ∈ s.old) {m : Mark}
    (marked : m ∈ p.marks) : s.OwnerAt (s.xMap p m.1) p (s.imageRun p) := by
  simp only [old,List.mem_append,List.mem_cons] at mem
  rcases mem with before | rfl | rfl | rfl | after
  · have inside := List.mem_append_left s.after before
    rw [s.image_of_outside valid inside]
    exact .lifted inside
  · simp only [imageRun,true_or,ite_true]
    have lo := s.entry_mark_before valid marked
    have cuts := (s.weak_bounds valid).2.1
    apply OwnerAt.entry
    rw [s.upper_part valid.firstDown.not_gt,ite_eq_right (by omega)]
    change m.1 < s.rightCut+1
    omega
  · rw [valid.emptyMarks] at marked
    cases marked
  · simp only [imageRun,or_true,ite_true]
    have inside := s.exit.mark_inside (List.all_eq_true.mp valid.runs.ordered _ s.exit_mem) marked
    rw [(s.pair_spans valid).2.2.2.2.1] at inside
    apply OwnerAt.exit
    rw [s.lower_part valid valid.secondDown,ite_eq_left inside.1.le,s.splitColumn_eq valid]
    omega
  · have inside := List.mem_append_right s.before after
    rw [s.image_of_outside valid inside]
    exact .lifted inside

private theorem station_mark_clear (valid : s.Valid) {p : Run} (mem : p ∈ s.old) {m : Mark}
    (marked : m ∈ p.marks) : m.1 ≠ s.leftCut ∧ m.1 ≠ s.rightCut := by
  have left : s.leftCut ∈ stationAbscissas s.old :=
    List.mem_append_right _ (List.mem_map_of_mem (f := Run.finish) s.empty_mem)
  have right : s.rightCut ∈ stationAbscissas s.old := (s.connected valid).1 ▸
    List.mem_append_right _ (List.mem_map_of_mem (f := Run.finish) s.entry_mem)
  exact ⟨fun eq => valid.path.marks p mem m marked (eq.symm ▸ left),
    fun eq => valid.path.marks p mem m marked (eq.symm ▸ right)⟩

private theorem mark_low_inside (valid : s.Valid) {p : Run} (mem : p ∈ s.old) {m : Mark}
    (marked : m ∈ p.marks) (inner : ¬ s.Exterior m.1)
    (ne : p.height ≠ s.emptyRun.height) : p.height < s.emptyRun.height := by
  by_contra no
  have high : s.emptyRun.height ≤ p.height := Nat.le_of_not_gt no
  exact inner (s.mark_outside_band valid mem marked (lt_of_le_of_ne high ne.symm))

private def Seen (runs : List Run) (lower upper : Run) (a b : Nat) (m : Mark) : Bool :=
  a < m.1 && m.1 < b && visible runs lower upper m.1

private def weight (p : Bool) (m : Mark) : Int := if p then m.2.turn else 0

private def sumMarks (runs : List Run) (f : Run → Mark → Int) : Int :=
  (runs.map fun r => (r.marks.map (f r)).sum).sum

private theorem sumMarks_congr {runs : List Run} {f g : Run → Mark → Int}
    (agrees : ∀ p ∈ runs, ∀ m ∈ p.marks, f p m = g p m) :
    sumMarks runs f = sumMarks runs g := by
  unfold sumMarks
  apply congrArg List.sum
  apply List.map_congr_left
  intro p pm
  exact congrArg List.sum (List.map_congr_left (agrees p pm))

private theorem sumMarks_add {runs : List Run} (f g : Run → Mark → Int) :
    sumMarks runs (fun r m => f r m + g r m) = sumMarks runs f + sumMarks runs g := by
  have sums {α : Type} (xs : List α) (f g : α → Int) :
      (xs.map (fun a => f a + g a)).sum = (xs.map f).sum + (xs.map g).sum := by
    induction xs <;> simp_all [add_assoc,add_left_comm]
  unfold sumMarks
  simp only [sums]

private theorem balance_eq_marks (runs : List Run) (r : Run) (a b : Nat) :
    visibleBalance runs r a b = sumMarks runs (fun p m => weight (Seen runs p r a b m) m) := by
  unfold visibleBalance sumMarks
  apply congrArg List.sum
  apply List.map_congr_left
  intro p _
  change balanceWhere (Seen runs p r a b) p.marks = _
  generalize p.marks = ms
  induction ms with
  | nil => rfl
  | cons m ms ih =>
    cases h : Seen runs p r a b m <;> simp [balanceWhere,h,weight,balance] at ih ⊢ <;> rw [ih]

private theorem balance_image_marks (valid : s.Valid) (r : Run) (a b : Nat) :
    visibleBalance s.new r a b =
      sumMarks s.old (fun p m => weight (Seen s.new (s.imageRun p) r a b (s.imageMark p m)) m) := by
  rw [balance_eq_marks]
  let select (p : Run) (m : Mark) := Seen s.new p r a b m
  change sumMarks s.new (fun p m => weight (select p m) m) =
    sumMarks s.old (fun p m => weight (select (s.imageRun p) (s.imageMark p m)) m)
  unfold sumMarks new old
  simp only [List.map_append,List.map_cons,List.sum_append,List.sum_cons,List.map_map,Function.comp_def]
  have surrounding (l : List Run) (within : ∀ p ∈ l, p ∈ s.outside) :
      (l.map fun p => ((s.lift p).marks.map (fun m => weight (select (s.lift p) m) m)).sum) =
      l.map fun p => (p.marks.map (fun m => weight (select (s.imageRun p) (s.imageMark p m)) m)).sum := by
    apply List.map_congr_left
    intro p pm
    rw [s.image_of_outside valid (within p pm)]
    change ((p.marks.map (s.imageMark p)).map _).sum = _
    congr 1
    rw [List.map_map]
    rfl
  rw [surrounding s.before (fun p hp => List.mem_append_left _ hp),
    surrounding s.after (fun p hp => List.mem_append_right _ hp)]
  have zero : s.emptyRun.marks = [] := valid.emptyMarks
  simp only [merged,imageRun,true_or,or_true,ite_true,zero,List.map_nil,List.sum_nil,Int.zero_add,
    List.map_append,List.map_map,Function.comp_def,List.sum_append,imageMark,weight,add_assoc]
  rfl

private theorem blocked_by_empty_run (valid : s.Valid) {p q : Run} {x : Nat}
    (low : p.height < s.emptyRun.height) (high : s.emptyRun.height < q.height)
    (lo : s.leftCut ≤ x) (hi : x ≤ s.rightCut) :
    visible s.old p q x = false := by
  have covers : s.emptyRun.covers x = true := by
    simp [Run.covers,(s.pair_spans valid).2.2.1,(s.pair_spans valid).2.2.2.1,lo,hi]
  have blocker : (s.old.any fun t => p.height < t.height && t.height < q.height && t.covers x) = true := by
    exact List.any_eq_true.mpr ⟨s.emptyRun,s.empty_mem,by simp [low,high,covers]⟩
  simp [visible,blocker]

private theorem seen_lift_ordinary (valid : s.Valid) {q p : Run} (qm : q ∈ s.outside)
    {a b : Nat} (segment : (a,b) ∈ q.segments)
    {m : Mark} (pm : p ∈ s.old) (marked : m ∈ p.marks)
    (region : s.Exterior m.1 ∨ (p.height < s.emptyRun.height ∧ q.height < s.emptyRun.height)) :
    Seen s.new (s.imageRun p) (s.lift q) (s.xMap q a) (s.xMap q b) (s.imageMark p m) =
      Seen s.old p q a b m := by
  have owner := s.owner_of_old_mark valid pm marked
  have same := s.agreeing_map valid region
  have mono := s.xMap_strict q
  change (decide (s.xMap q a < s.xMap p m.1) && decide (s.xMap p m.1 < s.xMap q b) &&
    visible s.new (s.imageRun p) (s.lift q) (s.xMap p m.1)) = Seen s.old p q a b m
  apply Bool.eq_iff_iff.mpr
  simp only [Seen,Bool.and_eq_true,decide_eq_true_eq]
  have regionEq : (s.xMap q a < s.xMap p m.1 ∧ s.xMap p m.1 < s.xMap q b) ↔ (a < m.1 ∧ m.1 < b) := by
    simp only [same,mono.lt_iff_lt]
  rw [regionEq]
  by_cases inGap : a < m.1 ∧ m.1 < b
  · have mem := Run.segment_endpoints_mem segment
    have ordered := List.all_eq_true.mp valid.runs.ordered q (s.outside_mem qm)
    have orderA := (q.point_between_edges ordered mem.1).1.trans inGap.1.le
    have orderB := inGap.2.le.trans (q.point_between_edges ordered mem.2).2
    have qCover : (s.lift q).covers (s.xMap p m.1) = true := by
      rw [same,lift_cover]
      simp [Run.covers,orderA,orderB]
    rw [s.visible_ordinary valid owner (.lifted qm) (s.mark_cover valid pm marked) qCover region]
  · simp [inGap]

private theorem seen_lift_band (valid : s.Valid) {q p : Run} (qm : q ∈ s.outside)
    (high : s.emptyRun.height < q.height) {a b : Nat} {m : Mark} (pm : p ∈ s.old) (marked : m ∈ p.marks)
    (inner : ¬ s.Exterior m.1) :
    Seen s.new (s.imageRun p) (s.lift q) (s.xMap q a) (s.xMap q b) (s.imageMark p m) = true ↔
      (s.Collector q ∧ a ≤ s.rightCut ∧ s.rightCut < b) ∧ Seen s.old p s.emptyRun s.leftCut s.rightCut m = true := by
  have owner := s.owner_of_old_mark valid pm marked
  have ne := s.station_mark_clear valid pm marked
  have low := s.mark_low_inside valid pm marked inner (owner.notEmptyHeight valid)
  have inBand : s.leftCut < m.1 ∧ m.1 < s.rightCut := by unfold Exterior at inner; omega
  have lo := inBand.1.le
  have hi := inBand.2.le
  have same := s.lower_part valid low m.1
  rw [ite_eq_left lo] at same
  have source : s.OwnerAt (m.1+s.width) p (s.imageRun p) := same ▸ owner
  have visible := s.visible_collected valid source low (s.mark_cover valid pm marked) lo hi qm high
  have bounds := s.splitColumn_eq valid
  have leftCond : s.xMap q a < m.1+s.width ↔ a ≤ s.rightCut := by
    rw [s.upper_part high.not_gt]
    unfold splitColumn at bounds
    split_ifs <;> omega
  have rightCond : m.1+s.width < s.xMap q b ↔ s.rightCut < b := by
    rw [s.upper_part high.not_gt]
    unfold splitColumn at bounds
    split_ifs <;> omega
  simp only [Seen,imageMark,same,Bool.and_eq_true,decide_eq_true_eq,leftCond,rightCond,visible,inBand.1,inBand.2,
    and_true,true_and]
  tauto

open Classical in
private theorem lifted_balance_formula (valid : s.Valid) {q : Run} (qm : q ∈ s.outside)
    {a b : Nat} (segment : (a,b) ∈ q.segments) :
    visibleBalance s.new (s.lift q) (s.xMap q a) (s.xMap q b) =
      visibleBalance s.old q a b +
        (if s.Collector q ∧ a ≤ s.rightCut ∧ s.rightCut < b
          then visibleBalance s.old s.emptyRun s.leftCut s.rightCut else 0) := by
  classical
  let collect : Prop := s.Collector q ∧ a ≤ s.rightCut ∧ s.rightCut < b
  let original (p : Run) (m : Mark) := weight (Seen s.old p q a b m) m
  let contribution (p : Run) (m : Mark) :=
    if collect then weight (Seen s.old p s.emptyRun s.leftCut s.rightCut m) m else 0
  rw [s.balance_image_marks valid,balance_eq_marks s.old q]
  calc
    _ = sumMarks s.old (fun p m => original p m + contribution p m) := by
      apply sumMarks_congr
      intro p pm m marked
      have owner := s.owner_of_old_mark valid pm marked
      by_cases outside : s.Exterior m.1
      · rw [s.seen_lift_ordinary valid qm segment pm marked (Or.inl outside)]
        have clear : Seen s.old p s.emptyRun s.leftCut s.rightCut m = false := by
          have bad : ¬ (s.leftCut < m.1 ∧ m.1 < s.rightCut) := by unfold Exterior at outside; omega
          rw [Bool.eq_false_iff]
          intro both
          change (decide (s.leftCut < m.1) && decide (m.1 < s.rightCut) &&
            visible s.old p s.emptyRun m.1) = true at both
          simp only [Bool.and_eq_true,decide_eq_true_eq] at both
          exact bad both.1
        simp [original,contribution,clear,weight]
      · have low := s.mark_low_inside valid pm marked outside (owner.notEmptyHeight valid)
        by_cases lower : q.height < s.emptyRun.height
        · rw [s.seen_lift_ordinary valid qm segment pm marked (Or.inr ⟨low,lower⟩)]
          have none : ¬ collect := fun h => lower.not_gt h.1.1.1
          simp [original,contribution,none]
        · have diff := (s.outside_height valid qm).2.1
          have high : s.emptyRun.height < q.height := by omega
          have inside : s.leftCut ≤ m.1 ∧ m.1 ≤ s.rightCut := by unfold Exterior at outside; omega
          have none := s.blocked_by_empty_run valid low high inside.1 inside.2
          have seen := s.seen_lift_band valid qm high (a := a) (b := b) pm marked outside
          change Seen s.new (s.imageRun p) (s.lift q) (s.xMap q a) (s.xMap q b) (s.imageMark p m) = true ↔
            collect ∧ Seen s.old p s.emptyRun s.leftCut s.rightCut m = true at seen
          have seenEq : Seen s.new (s.imageRun p) (s.lift q) (s.xMap q a) (s.xMap q b) (s.imageMark p m) =
              if collect then Seen s.old p s.emptyRun s.leftCut s.rightCut m else false := by
            apply Bool.eq_iff_iff.mpr
            rw [seen]
            by_cases h : collect <;> simp [h]
          have vanish : Seen s.old p q a b m = false := by simp [Seen,none]
          rw [seenEq]
          by_cases h : collect <;> simp [original,contribution,vanish,weight,h]
    _ = _ := by
      rw [sumMarks_add]
      change _ + sumMarks s.old contribution = _ + (if collect then _ else 0)
      by_cases h : collect <;>
        simp [original,contribution,h,sumMarks,balance_eq_marks,weight]

private theorem lower_at_shifted_probe (valid : s.Valid) {q : Run} (qm : q ∈ s.outside)
    (roof : s.Roof q) {x : Nat} (lo : s.leftCut ≤ x) (hi : x ≤ s.rightCut)
    (under : ∃ t ∈ s.new, t.height < (s.lift q).height ∧ Unit t (x+s.width)) :
    ∃ r ∈ s.old, r.height < q.height ∧
      ((r.height < s.emptyRun.height ∧ Unit r x) ∨ (r ∈ s.outside ∧ s.Roof r)) := by
  obtain ⟨t,tm,below,inside⟩ := under
  obtain ⟨r,own⟩ := s.has_owner (x+s.width) tm
  have top := (s.roof_cover valid roof.1 lo hi).mpr roof
  have lowCover : t.covers (x+s.width) = true := by simp [Run.covers,inside.1,inside.2.le]
  have lower := (own.order (.lifted qm) valid lowCover top).mp below
  refine ⟨r,own.oldMem,lower,?_⟩
  by_cases low : r.height < s.emptyRun.height
  · have read := s.lower_part valid low x
    rw [ite_eq_left lo] at read
    have seam : s.splitColumn ≤ x+s.width := by rw [s.splitColumn_eq valid]; omega
    have src : s.OwnerAt (s.xMap r x) r t := read.symm ▸ own
    have rc : Unit r x := (src.unit_eq valid rfl (Or.inr (read.symm ▸ seam))).mp (read.symm ▸ inside)
    exact Or.inl ⟨low,rc⟩
  · have diff := own.notEmptyHeight valid
    have high : s.emptyRun.height < r.height := by omega
    obtain ⟨original,rs,_⟩ := s.cover_of_high_owner valid own high lo hi lowCover
    exact Or.inr ⟨original,rs⟩

private theorem lifted_constrained_inherits (valid : s.Valid) {q : Run} (qm : q ∈ s.outside)
    {a b : Nat} (seg : (a,b) ∈ q.segments)
    (covered : constrained s.new (s.lift q) (s.xMap q a) (s.xMap q b) = true) :
    constrained s.old q a b = true := by
  have ord := List.all_eq_true.mp valid.runs.ordered q (s.outside_mem qm)
  have ⟨alo,bhi⟩ := Run.segment_endpoints_mem seg
  have lo := (q.point_between_edges ord alo).1
  have hi := (q.point_between_edges ord bhi).2
  have mono := s.xMap_strict q
  have below := (constrained_iff _ _ _ _).mp covered
  apply (constrained_iff _ _ _ _).mpr
  intro x lx hx
  by_cases critical : x = s.rightCut ∧ ¬ q.height < s.emptyRun.height
  · obtain ⟨rfl,high⟩ := critical
    have ne := (s.outside_height valid qm).2.1
    have above : s.emptyRun.height < q.height := by omega
    have roof : s.Roof q := ⟨above,lo.trans lx,hx.trans_le hi⟩
    have aLo : s.xMap q a ≤ s.rightCut+s.width := by
      rw [s.upper_part high,ite_eq_right lx.not_gt]
      omega
    have bHi : s.rightCut+s.width < s.xMap q b := by
      rw [s.upper_part high,ite_eq_left hx]
      omega
    have cuts := (s.weak_bounds valid).2.1
    obtain ⟨r, mem, ht, low | tall⟩ :=
      s.lower_at_shifted_probe valid qm roof cuts.le le_rfl (below _ aLo bHi)
    · exact ⟨r,mem,ht,low.2⟩
    · exact ⟨r,mem,ht,tall.2.2⟩
  · have witness := below _ (mono.monotone lx) (mono hx)
    have side : x ≠ s.rightCut ∨ q.height < s.emptyRun.height := by tauto
    exact s.covered_sample valid side (.lifted qm)
      (by simpa only [Unit,(s.lift_span q).1,(s.lift_span q).2.1] using
        And.intro (mono.monotone (lo.trans lx)) (mono (hx.trans_le hi))) witness

private theorem lift_segments (r : Run) :
    (s.lift r).segments = r.segments.map (fun (a,b) => (s.xMap r a,s.xMap r b)) := by
  have order : CoordinateOrder [r] (s.xMap r) (fun _ => s.yMap r) := by
    refine ⟨fun _ _ => (s.xMap_strict r).lt_iff_lt, ?_⟩
    simp [RayDiagram.heights]
  exact order.segments List.mem_cons_self

private theorem lifted_balance_zero (valid : s.Valid) {q : Run} (qm : q ∈ s.outside)
    {i j : Nat} (segment : (i,j) ∈ (s.lift q).segments)
    (covered : constrained s.new (s.lift q) i j = true) : visibleBalance s.new (s.lift q) i j = 0 := by
  classical
  rw [s.lift_segments q] at segment
  obtain ⟨⟨a,b⟩,seg,eq⟩ := List.mem_map.mp segment
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
  have original := balance_of_balancedSegments valid.runs.balanced (s.outside_mem qm) seg
    (s.lifted_constrained_inherits valid qm seg covered)
  rw [s.lifted_balance_formula valid qm seg,original,Int.zero_add]
  split
  · rename_i h
    obtain ⟨collector,aLo,bHi⟩ := h
    have cuts := (s.weak_bounds valid).2.1
    have emptyHas : constrained s.old s.emptyRun s.leftCut s.rightCut = true := by
      apply (constrained_iff _ _ _ _).mpr
      intro x lo hi
      have lower := (constrained_iff _ _ _ _).mp covered
      have left : s.xMap q a ≤ x+s.width := by
        rw [s.upper_part collector.1.1.not_gt,ite_eq_right aLo.not_gt]
        have seam := s.splitColumn_eq valid
        unfold splitColumn at seam
        omega
      have right : x+s.width < s.xMap q b := by
        rw [s.upper_part collector.1.1.not_gt,ite_eq_left bHi]
        omega
      obtain ⟨r,rm,_,low | high⟩ :=
        s.lower_at_shifted_probe valid qm collector.1 lo hi.le (lower _ left right)
      · exact ⟨r,rm,low.1,low.2⟩
      · have lowerThan := ‹r.height < q.height›
        exact (lowerThan.not_ge (collector.2 _ high.1 high.2)).elim
    have emptyGap : (s.leftCut,s.rightCut) ∈ s.emptyRun.segments := by
      have opposite : s.emptyRun.forward = false := by
        have le : s.emptyRun.finish ≤ s.emptyRun.start := cuts.le
        simp [Run.forward,le.not_gt]
      simp [Run.segments,Run.points,valid.emptyMarks,opposite,leftCut,rightCut]
    exact balance_of_balancedSegments valid.runs.balanced s.empty_mem emptyGap emptyHas
  · rfl

private theorem mark_map_position (valid : s.Valid) {p : Run} (pm : p ∈ s.old) {m : Mark}
    (marked : m ∈ p.marks) :
    (s.xMap p m.1 < s.splitColumn ↔ m.1 < s.leftCut) ∧
      (m.1 < s.leftCut → s.xMap p m.1 = m.1) ∧
      (s.leftCut ≤ m.1 → s.xMap p m.1 = m.1+s.width) := by
  have cuts := (s.weak_bounds valid).2.1
  have seam := s.splitColumn_eq valid
  have own := s.owner_of_old_mark valid pm marked
  have upper : s.leftCut ≤ m.1 → s.xMap p m.1 = m.1+s.width := by
    intro h
    by_cases later : s.rightCut < m.1
    · simp [xMap,later]
    · have interior : ¬ s.Exterior m.1 := by unfold Exterior; omega
      have low := s.mark_low_inside valid pm marked interior (own.notEmptyHeight valid)
      exact (s.lower_part valid low m.1).trans (ite_eq_left h)
  have lower : m.1 < s.leftCut → s.xMap p m.1 = m.1 := by
    intro h
    simp [xMap,(h.trans cuts).not_gt,h.not_ge]
  refine ⟨?_,lower,upper⟩
  rcases lt_or_ge m.1 s.leftCut with lt | ge
  · rw [lower lt]
    unfold splitColumn
    simp [lt,(lt.trans cuts).trans (Nat.lt_succ_self _)]
  · rw [upper ge,seam]
    simp [ge.not_gt,Nat.not_lt_of_ge (by omega : s.leftCut+s.width ≤ m.1+s.width)]

private theorem merged_visible_left (valid : s.Valid) {p : Run} (pm : p ∈ s.old) {m : Mark} (marked : m ∈ p.marks)
    (left : m.1 < s.leftCut) (covered : s.merged.covers (s.xMap p m.1) = true) :
    visible s.new (s.imageRun p) s.merged (s.xMap p m.1) = visible s.old p s.entry m.1 :=
  s.visible_ordinary valid (s.owner_of_old_mark valid pm marked)
    (.entry ((s.mark_map_position valid pm marked).1.mpr left)) (s.mark_cover valid pm marked)
    covered (Or.inl (Or.inl left))

private theorem merged_visible_right (valid : s.Valid) {p : Run} (pm : p ∈ s.old) {m : Mark} (marked : m ∈ p.marks)
    (right : s.leftCut ≤ m.1) (covered : s.merged.covers (s.xMap p m.1) = true) :
    visible s.new (s.imageRun p) s.merged (s.xMap p m.1) = visible s.old p s.exit m.1 := by
  have own := s.owner_of_old_mark valid pm marked
  have past : s.splitColumn ≤ s.xMap p m.1 := Nat.le_of_not_gt
    ((s.mark_map_position valid pm marked).1.not.mpr right.not_gt)
  refine s.visible_ordinary valid own (.exit past) (s.mark_cover valid pm marked) covered ?_
  by_cases outside : s.Exterior m.1
  · exact Or.inl outside
  · exact Or.inr ⟨s.mark_low_inside valid pm marked outside (own.notEmptyHeight valid),valid.secondDown⟩

private def entryOpen : List Nat := s.entry.start :: s.entry.marks.map Prod.fst
private def exitOpen : List Nat := s.exit.marks.map Prod.fst ++ [s.exit.finish]
private theorem entry_ne : s.entryOpen ≠ [] := by simp [entryOpen]
private theorem exit_ne : s.exitOpen ≠ [] := by simp [exitOpen]

private def lastEntry : Nat := s.entryOpen.getLast s.entry_ne
private def firstExit : Nat := s.exitOpen.headD s.exit.finish

private theorem entry_segments (valid : s.Valid) :
    s.entry.segments = adjacentPairs (s.entryOpen ++ [s.rightCut]) := by
  simp [Run.segments,valid.forward,Run.points,entryOpen,(s.connected valid).1,adjacentPairs]

private theorem exit_segments (valid : s.Valid) :
    s.exit.segments = adjacentPairs (s.leftCut :: s.exitOpen) := by
  simp [Run.segments,s.entry_exit_forward valid,Run.points,exitOpen,(s.connected valid).2,adjacentPairs]

private theorem last_entry_segment (valid : s.Valid) :
    (s.lastEntry,s.rightCut) ∈ s.entry.segments := by
  rw [s.entry_segments valid]
  have ends := List.dropLast_append_getLast s.entry_ne
  change s.entryOpen.dropLast ++ [s.lastEntry] = s.entryOpen at ends
  rw [← ends,List.append_assoc,List.singleton_append]
  exact adjacent _ _ _ _

private theorem first_exit_segment (valid : s.Valid) :
    (s.leftCut,s.firstExit) ∈ s.exit.segments := by
  rw [s.exit_segments valid]
  cases h : s.exitOpen with
  | nil => exact (s.exit_ne h).elim
  | cons p ps => simp [firstExit,h,adjacentPairs]

private theorem end_spans (valid : s.Valid) :
    s.lastEntry < s.rightCut ∧ s.leftCut < s.firstExit := by
  have order := List.all_eq_true.mp valid.runs.ordered
  exact ⟨s.entry.segment_lt (order _ s.entry_mem) (s.last_entry_segment valid),
    s.exit.segment_lt (order _ s.exit_mem) (s.first_exit_segment valid)⟩

private theorem merged_points :
    s.merged.points = s.entryOpen.map (s.xMap s.entry) ++ s.exitOpen.map (s.xMap s.exit) := by
  simp [merged,Run.points,entryOpen,exitOpen,List.map_map,Function.comp_def,List.append_assoc]

private theorem adjacent_append_open (as bs : List Nat) (ha : as ≠ []) (hb : bs ≠ []) :
    adjacentPairs (as ++ bs) =
      adjacentPairs as ++ (as.getLast ha,bs.headD 0) :: adjacentPairs bs := by
  have ends := List.dropLast_append_getLast ha
  conv_lhs => rw [← ends,List.append_assoc,List.singleton_append,adjacent_split]
  rw [ends]
  cases bs with
  | nil => exact (hb rfl).elim
  | cons b bs => rfl

private theorem merged_segments (valid : s.Valid) :
    s.merged.segments =
      (adjacentPairs s.entryOpen).map (fun (a,b) => (s.xMap s.entry a,s.xMap s.entry b)) ++
      (s.xMap s.entry s.lastEntry,s.xMap s.exit s.firstExit) ::
      (adjacentPairs s.exitOpen).map (fun (a,b) => (s.xMap s.exit a,s.xMap s.exit b)) := by
  have hd : (s.exitOpen.map (s.xMap s.exit)).headD 0 = s.xMap s.exit s.firstExit := by
    cases h : s.exitOpen with
    | nil => exact (s.exit_ne h).elim
    | cons b bs => simp [firstExit,h]
  have tl : (s.entryOpen.map (s.xMap s.entry)).getLast (by simpa using s.entry_ne) =
      s.xMap s.entry s.lastEntry := by
    rw [List.getLast_map,lastEntry]
  unfold Run.segments
  rw [ite_eq_left (s.merged_span valid).2.2,s.merged_points]
  change adjacentPairs (_ ++ _) = _
  rw [adjacent_append_open _ _ (by simpa using s.entry_ne) (by simpa using s.exit_ne),hd,tl,
    adjacent_map,adjacent_map]
  rfl

private theorem ordinary_entry {a b : Nat} (valid : s.Valid)
    (seg : (a,b) ∈ adjacentPairs s.entryOpen) :
    (a,b) ∈ s.entry.segments ∧ b < s.leftCut := by
  have aSeg : (a,b) ∈ s.entry.segments := by
    rw [s.entry_segments valid]
    cases h : s.entryOpen with
    | nil => exact (s.entry_ne h).elim
    | cons p ps =>
      have eq := adjacent_append_open _ [s.rightCut] (List.cons_ne_nil p ps) (by simp)
      rw [eq]
      exact List.mem_append_left _ (h ▸ seg)
  have bMem : b ∈ s.entry.marks.map Prod.fst :=
    by simpa only [entryOpen,List.tail_cons] using (List.of_mem_zip seg).2
  obtain ⟨m,hm,rfl⟩ := List.mem_map.mp bMem
  exact ⟨aSeg,s.entry_mark_before valid hm⟩

private theorem ordinary_exit {a b : Nat} (valid : s.Valid)
    (seg : (a,b) ∈ adjacentPairs s.exitOpen) :
    (a,b) ∈ s.exit.segments ∧ s.leftCut ≤ a := by
  have aSeg : (a,b) ∈ s.exit.segments := by
    rw [s.exit_segments valid]
    cases h : s.exitOpen with
    | nil => exact (s.exit_ne h).elim
    | cons p ps =>
      simp only [adjacentPairs,List.tail_cons,List.zip_cons_cons,List.mem_cons]
      have tailSeg : (a,b) ∈ adjacentPairs (p :: ps) := h ▸ seg
      exact Or.inr tailSeg
  have mem := (Run.segment_endpoints_mem aSeg).1
  have bound := (s.exit.point_between_edges (List.all_eq_true.mp valid.runs.ordered _ s.exit_mem) mem).1
  exact ⟨aSeg,(s.pair_spans valid).2.2.2.2.1 ▸ bound⟩

private def InOptional (gap : Option (Nat × Nat)) (x : Nat) : Prop :=
  match gap with
  | none => False
  | some (a,b) => a < x ∧ x < b

private def seenOptional (runs : List Run) (p q : Run) (gap : Option (Nat × Nat)) (m : Mark) : Bool :=
  match gap with
  | none => false
  | some (a,b) => Seen runs p q a b m

private def balanceOptional (runs : List Run) (r : Run) (gap : Option (Nat × Nat)) : Int :=
  match gap with
  | none => 0
  | some (a,b) => visibleBalance runs r a b

private theorem seenOptional_true (runs : List Run) (p q : Run) (gap : Option (Nat × Nat)) (m : Mark) :
    seenOptional runs p q gap m = true ↔ InOptional gap m.1 ∧ visible runs p q m.1 = true := by
  rcases gap with _ | ⟨a,b⟩ <;> simp [seenOptional,InOptional,Seen]

private theorem balanceOptional_sum (runs : List Run) (r : Run) (gap : Option (Nat × Nat)) :
    balanceOptional runs r gap = sumMarks runs (fun p m => weight (seenOptional runs p r gap m) m) := by
  rcases gap with _ | ⟨a,b⟩
  · simp [balanceOptional,sumMarks,weight,seenOptional]
  · exact balance_eq_marks runs r a b

private theorem merged_balance_formula (valid : s.Valid)
    {i j : Nat} (segment : (i,j) ∈ s.merged.segments)
    (lg rg : Option (Nat × Nat))
    (lValid : ∀ a b, lg = some (a,b) → (a,b) ∈ s.entry.segments)
    (rValid : ∀ a b, rg = some (a,b) → (a,b) ∈ s.exit.segments)
    (lRange : ∀ x, x < s.leftCut → (i < x ∧ x < j ↔ InOptional lg x))
    (rRange : ∀ x, s.leftCut < x → (i < x+s.width ∧ x+s.width < j ↔ InOptional rg x)) :
    visibleBalance s.new s.merged i j = balanceOptional s.old s.entry lg + balanceOptional s.old s.exit rg := by
  rw [s.balance_image_marks valid,balanceOptional_sum,balanceOptional_sum,← sumMarks_add]
  apply sumMarks_congr
  intro p pm m marked
  have ⟨l,r⟩ := Run.segment_endpoints_mem segment
  have ordered := List.all_eq_true.mp (s.ordered valid) s.merged (by simp [new])
  have covers (inGap : i < s.xMap p m.1 ∧ s.xMap p m.1 < j) : s.merged.covers (s.xMap p m.1) = true := by
    have lo := (s.merged.point_between_edges ordered l).1.trans inGap.1.le
    have hi := inGap.2.le.trans (s.merged.point_between_edges ordered r).2
    simp [Run.covers,lo,hi]
  obtain ⟨_,leftMap,rightMap⟩ := s.mark_map_position valid pm marked
  by_cases left : m.1 < s.leftCut
  · have clear : seenOptional s.old p s.exit rg m = false := by
      rw [Bool.eq_false_iff]
      intro seen
      obtain ⟨has,_⟩ := (seenOptional_true _ _ _ _ _).mp seen
      rcases rg with _ | ⟨a,b⟩
      · exact has
      · have oldOrder := List.all_eq_true.mp valid.runs.ordered s.exit s.exit_mem
        have lower := (s.exit.point_between_edges oldOrder (Run.segment_endpoints_mem (rValid a b rfl)).1).1
        rw [(s.pair_spans valid).2.2.2.2.1] at lower
        change a < m.1 ∧ m.1 < b at has
        omega
    have seenEq :
        Seen s.new (s.imageRun p) s.merged i j (s.imageMark p m) = seenOptional s.old p s.entry lg m := by
      change (decide (i < s.xMap p m.1) && decide (s.xMap p m.1 < j) &&
        visible s.new (s.imageRun p) s.merged (s.xMap p m.1)) = _
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.and_eq_true,decide_eq_true_eq,seenOptional_true,leftMap left,lRange _ left]
      by_cases was : InOptional lg m.1
      · have now := (lRange _ left).mpr was
        have inNew : i < s.xMap p m.1 ∧ s.xMap p m.1 < j := by simpa only [leftMap left] using now
        have visible := s.merged_visible_left valid pm marked left (covers inNew)
        rw [leftMap left] at visible
        rw [visible]
      · simp [was]
    rw [seenEq,clear]
    simp [weight]
  · have right : s.leftCut ≤ m.1 := Nat.le_of_not_gt left
    have strict : s.leftCut < m.1 := lt_of_le_of_ne right (s.station_mark_clear valid pm marked).1.symm
    have clear : seenOptional s.old p s.entry lg m = false := by
      rw [Bool.eq_false_iff]
      intro seen
      obtain ⟨has,visibleOld⟩ := (seenOptional_true _ _ _ _ _).mp seen
      rcases lg with _ | ⟨a,b⟩
      · exact has
      · have oldOrder := List.all_eq_true.mp valid.runs.ordered s.entry s.entry_mem
        have upper := (s.entry.point_between_edges oldOrder (Run.segment_endpoints_mem (lValid a b rfl)).2).2
        rw [(s.pair_spans valid).2.1] at upper
        change a < m.1 ∧ m.1 < b at has
        have bound : m.1 ≤ s.rightCut := has.2.le.trans upper
        have inside : ¬ s.Exterior m.1 := by unfold Exterior; omega
        have low := s.mark_low_inside valid pm marked inside ((s.owner_of_old_mark valid pm marked).notEmptyHeight valid)
        rw [s.blocked_by_empty_run valid low valid.firstDown right bound] at visibleOld
        contradiction
    have seenEq :
        Seen s.new (s.imageRun p) s.merged i j (s.imageMark p m) = seenOptional s.old p s.exit rg m := by
      change (decide (i < s.xMap p m.1) && decide (s.xMap p m.1 < j) &&
        visible s.new (s.imageRun p) s.merged (s.xMap p m.1)) = _
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.and_eq_true,decide_eq_true_eq,seenOptional_true,rightMap right,rRange _ strict]
      by_cases was : InOptional rg m.1
      · have now := (rRange _ strict).mpr was
        have inNew : i < s.xMap p m.1 ∧ s.xMap p m.1 < j := by simpa only [rightMap right] using now
        have visible := s.merged_visible_right valid pm marked right (covers inNew)
        rw [rightMap right] at visible
        rw [visible]
      · simp [was]
    rw [seenEq,clear]
    simp [weight]

private theorem merged_constrained_entry (valid : s.Valid) {i j a b : Nat}
    (seg : (i,j) ∈ s.merged.segments) (oldSeg : (a,b) ∈ s.entry.segments)
    (includes : ∀ x, a ≤ x → x < b → x < s.leftCut → i ≤ x ∧ x < j)
    (covered : constrained s.new s.merged i j = true) : constrained s.old s.entry a b = true := by
  have ord := List.all_eq_true.mp (s.ordered valid) s.merged (by simp [new])
  have ⟨ip,jp⟩ := Run.segment_endpoints_mem seg
  have l := (s.merged.point_between_edges ord ip).1
  have u := (s.merged.point_between_edges ord jp).2
  have eOrder := List.all_eq_true.mp valid.runs.ordered s.entry s.entry_mem
  have bHi := (s.entry.point_between_edges eOrder (Run.segment_endpoints_mem oldSeg).2).2
  rw [(s.pair_spans valid).2.1] at bHi
  have cuts := (s.weak_bounds valid).2.1
  apply (constrained_iff _ _ _ _).mpr
  intro x lo hi
  by_cases left : x < s.leftCut
  · have now := includes x lo hi left
    have mapped : s.xMap s.entry x = x := by
      rw [s.upper_part valid.firstDown.not_gt,ite_eq_right (left.trans cuts).not_gt]
    have own : s.OwnerAt (s.xMap s.entry x) s.entry s.merged :=
      .entry (by rw [mapped]; unfold splitColumn; omega)
    refine s.covered_sample valid (Or.inl (by omega)) own ?_ ?_
    · rw [mapped]
      exact ⟨l.trans now.1,now.2.trans_le u⟩
    · rw [mapped]
      exact (constrained_iff _ _ _ _).mp covered _ now.1 now.2
  · exact ⟨s.emptyRun,s.empty_mem,valid.firstDown,
      by simpa only [Unit,(s.pair_spans valid).2.2.1,(s.pair_spans valid).2.2.2.1] using
        And.intro (Nat.le_of_not_gt left) (hi.trans_le bHi)⟩

private theorem merged_constrained_exit (valid : s.Valid) {i j a b : Nat}
    (seg : (i,j) ∈ s.merged.segments) (oldSeg : (a,b) ∈ s.exit.segments)
    (includes : ∀ x, a ≤ x → x < b → i ≤ x+s.width ∧ x+s.width < j)
    (covered : constrained s.new s.merged i j = true) : constrained s.old s.exit a b = true := by
  have ord := List.all_eq_true.mp (s.ordered valid) s.merged (by simp [new])
  have ⟨ip,jp⟩ := Run.segment_endpoints_mem seg
  have l := (s.merged.point_between_edges ord ip).1
  have u := (s.merged.point_between_edges ord jp).2
  have eOrder := List.all_eq_true.mp valid.runs.ordered s.exit s.exit_mem
  have aLo := (s.exit.point_between_edges eOrder (Run.segment_endpoints_mem oldSeg).1).1
  rw [(s.pair_spans valid).2.2.2.2.1] at aLo
  apply (constrained_iff _ _ _ _).mpr
  intro x lo hi
  have now := includes x lo hi
  have entry := aLo.trans lo
  have mapped : s.xMap s.exit x = x+s.width := by rw [s.lower_part valid valid.secondDown,ite_eq_left entry]
  have own : s.OwnerAt (s.xMap s.exit x) s.exit s.merged :=
    .exit (by rw [mapped,s.splitColumn_eq valid]; omega)
  refine s.covered_sample valid (Or.inr valid.secondDown) own ?_ ?_
  · rw [mapped]
    exact ⟨l.trans now.1,now.2.trans_le u⟩
  · rw [mapped]
    exact (constrained_iff _ _ _ _).mp covered _ now.1 now.2

private theorem merged_balance_zero (valid : s.Valid) {i j : Nat}
    (segment : (i,j) ∈ s.merged.segments) (covered : constrained s.new s.merged i j = true) :
    visibleBalance s.new s.merged i j = 0 := by
  have shape := segment
  rw [s.merged_segments valid] at shape
  simp only [List.mem_append,List.mem_cons,List.mem_map] at shape
  have cuts := (s.weak_bounds valid).2.1
  rcases shape with ⟨⟨a,b⟩,adj,eq⟩ | eq | ⟨⟨a,b⟩,adj,eq⟩
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    obtain ⟨old, before⟩ := s.ordinary_entry valid adj
    have ord := List.all_eq_true.mp valid.runs.ordered s.entry s.entry_mem
    have ab := s.entry.segment_lt ord old
    have sa : s.xMap s.entry a = a :=
      (s.upper_part valid.firstDown.not_gt a).trans (ite_eq_right (by omega))
    have sb : s.xMap s.entry b = b :=
      (s.upper_part valid.firstDown.not_gt b).trans (ite_eq_right (by omega))
    have prior := s.merged_constrained_entry valid segment old
      (fun x lo hi _ => by simpa only [Prod.fst,Prod.snd,sa,sb] using And.intro lo hi) covered
    have zero := balance_of_balancedSegments valid.runs.balanced s.entry_mem old prior
    rw [s.merged_balance_formula valid segment (some (a,b)) none
      (fun _ _ h => by cases h; exact old) (by simp) (by simp [sa,sb,InOptional])
      (fun x hx => by
        change (_ ∧ x+s.width < s.xMap s.entry b) ↔ False
        exact iff_false_intro fun h => (not_lt_of_ge (show b ≤ x+s.width by omega)) (sb ▸ h.2))]
    simpa [balanceOptional] using zero
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    have ⟨ab,cd⟩ := s.end_spans valid
    have sa : s.xMap s.entry s.lastEntry = s.lastEntry :=
      (s.upper_part valid.firstDown.not_gt s.lastEntry).trans (ite_eq_right ab.not_gt)
    have sb : s.xMap s.exit s.firstExit = s.firstExit+s.width :=
      (s.lower_part valid valid.secondDown s.firstExit).trans (ite_eq_left cd.le)
    have seam := s.splitColumn_eq valid
    unfold splitColumn at seam
    have oldEntry := s.merged_constrained_entry valid segment (s.last_entry_segment valid)
      (fun x lo hi before => by rw [sa,sb]; omega) covered
    have oldExit := s.merged_constrained_exit valid segment (s.first_exit_segment valid)
      (fun x lo hi => by rw [sa,sb]; omega) covered
    have zl := balance_of_balancedSegments valid.runs.balanced s.entry_mem (s.last_entry_segment valid) oldEntry
    have zr := balance_of_balancedSegments valid.runs.balanced s.exit_mem (s.first_exit_segment valid) oldExit
    rw [s.merged_balance_formula valid segment (some (s.lastEntry,s.rightCut)) (some (s.leftCut,s.firstExit))
      (fun _ _ h => by cases h; exact s.last_entry_segment valid)
      (fun _ _ h => by cases h; exact s.first_exit_segment valid)
      (fun x before => by simp only [sa,sb,InOptional]; omega)
      (fun x after => by simp only [sa,sb,InOptional]; omega)]
    simp [balanceOptional,zl,zr]
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    obtain ⟨old,after⟩ := s.ordinary_exit valid adj
    have ord := List.all_eq_true.mp valid.runs.ordered s.exit s.exit_mem
    have ab := s.exit.segment_lt ord old
    have sa : s.xMap s.exit a = a+s.width :=
      (s.lower_part valid valid.secondDown a).trans (ite_eq_left after)
    have sb : s.xMap s.exit b = b+s.width :=
      (s.lower_part valid valid.secondDown b).trans (ite_eq_left (after.trans ab.le))
    have prior := s.merged_constrained_exit valid segment old
      (fun x lo hi => by rw [sa,sb]; omega) covered
    have zero := balance_of_balancedSegments valid.runs.balanced s.exit_mem old prior
    rw [s.merged_balance_formula valid segment none (some (a,b))
      (by simp) (fun _ _ h => by cases h; exact old)
      (fun x hx => by
        change (s.xMap s.exit a < x ∧ _) ↔ False
        exact iff_false_intro fun h => (not_lt_of_ge (show x ≤ a+s.width by omega)) (sa ▸ h.1))
      (fun x hx => by simp only [sa,sb,InOptional]; omega)]
    simpa [balanceOptional] using zero

private theorem balanced (valid : s.Valid) : balancedSegments s.new = true := by
  apply List.all_eq_true.mpr
  intro r mem
  apply List.all_eq_true.mpr
  rintro ⟨i,j⟩ segment
  change (!constrained s.new r i j || visibleBalance s.new r i j == 0) = true
  by_cases cover : constrained s.new r i j = true
  · rw [cover]
    have zero : visibleBalance s.new r i j = 0 := by
      rcases s.members mem with ⟨q,qm,rfl⟩ | rfl
      · exact s.lifted_balance_zero valid qm segment cover
      · exact s.merged_balance_zero valid segment cover
    simp [zero]
  · simp [cover]

private theorem conditions (valid : s.Valid) : RunConditions s.new :=
  ⟨s.ordered valid,s.heights valid,s.matched valid,s.balanced valid⟩

private def markLetters (r : Run) : List Junction :=
  r.marks.map fun m => if m.2 = .north then .north else .south

private def turnLetter (r t : Run) : Junction := if t.height < r.height then .east else .west

private theorem word_cons_two (r t : Run) (tail : List Run) :
    word (r :: t :: tail) = markLetters r ++ turnLetter r t :: word (t :: tail) := by simp [word,markLetters,turnLetter]

private def prefixWord (runs : List Run) : List Junction :=
  (adjacentPairs runs).flatMap fun (r,t) => markLetters r ++ [turnLetter r t]

private def suffixWord (runs : List Run) : List Junction :=
  (adjacentPairs runs).flatMap fun (r,t) => turnLetter r t :: markLetters t

private theorem word_suffix (r : Run) (tail : List Run) :
    word (r :: tail) = markLetters r ++ suffixWord (r :: tail) := by
  induction tail generalizing r with
  | nil => simp [word,markLetters,suffixWord,adjacentPairs]
  | cons t rest ih =>
    rw [word_cons_two,ih t]
    rfl

private theorem word_prefix (before : List Run) (r : Run) (tail : List Run) :
    word (before ++ r :: tail) = prefixWord (before ++ [r]) ++ word (r :: tail) := by
  induction before with
  | nil => rfl
  | cons t pre ih =>
    cases pre with
    | nil => simp [word_cons_two,prefixWord,adjacentPairs]
    | cons u rest =>
      change word (t :: u :: (rest ++ r :: tail)) = _
      change word (u :: (rest ++ r :: tail)) = prefixWord (u :: (rest ++ [r])) ++ _ at ih
      rw [word_cons_two,ih]
      change _ = prefixWord (t :: u :: (rest ++ [r])) ++ _
      simp [prefixWord,adjacentPairs,List.append_assoc]

private theorem word_context (before : List Run) (r : Run) (tail : List Run) :
    word (before ++ r :: tail) =
      prefixWord (before ++ [r]) ++ markLetters r ++ suffixWord (r :: tail) := by
  rw [word_prefix,word_suffix,List.append_assoc]

private theorem markLetters_lift (r : Run) : markLetters (s.lift r) = markLetters r := by
  simp only [markLetters,lift,Run.reindex,List.map_map,Function.comp_def]
  rfl

private theorem markLetters_merged : markLetters s.merged = markLetters s.entry ++ markLetters s.exit := by
  simp only [markLetters,merged,List.map_append,List.map_map,Function.comp_def]

private theorem prefix_read (valid : s.Valid) :
    prefixWord (s.before.map s.lift ++ [s.merged]) = prefixWord (s.before ++ [s.entry]) := by
  rw [s.prefix_map valid,prefixWord,adjacent_map,List.flatMap_map,prefixWord]
  apply List.flatMap_congr
  rintro ⟨p,q⟩ adj
  have pm := List.mem_append_left s.after (adjacent_preceding adj)
  have pn : p ≠ s.entry := fun eq => (s.outside_height valid pm).1 (congrArg Run.height eq)
  have marks : markLetters (s.prefixImage p) = markLetters p := by simp [prefixImage,pn,s.markLetters_lift]
  simp only [Prod.map,marks,turnLetter,(s.prefix_connector valid adj).2]

private theorem suffix_read (valid : s.Valid) :
    suffixWord (s.merged :: s.after.map s.lift) = suffixWord (s.exit :: s.after) := by
  rw [s.suffix_map valid,suffixWord,adjacent_map,List.flatMap_map,suffixWord]
  apply List.flatMap_congr
  rintro ⟨p,q⟩ adj
  have qm := List.mem_append_right s.before (List.of_mem_zip adj).2
  have qn : q ≠ s.exit := fun eq => (s.outside_height valid qm).2.2 (congrArg Run.height eq)
  have marks : markLetters (s.suffixImage q) = markLetters q := by simp [suffixImage,qn,s.markLetters_lift]
  simp only [Prod.map,marks,turnLetter,(s.suffix_connector valid adj).2]

private theorem read_contracted (valid : s.Valid) :
    word s.new = word (s.before ++ [s.entry]) ++ word (s.exit :: s.after) := by
  rw [new,word_context,s.prefix_read valid,s.markLetters_merged,s.suffix_read valid,word_prefix]
  conv_rhs => rw [word_suffix s.entry [],word_suffix s.exit s.after]
  simp [suffixWord,adjacentPairs,List.append_assoc]

private theorem bounded_abscissas (runs : List Run) :
    ∃ bound : Nat, ∀ r ∈ runs, ∀ x ∈ r.points, x ≤ bound := by
  refine ⟨((abscissas runs).max?).getD 0,?_⟩
  intro r hr x hx
  have mem : x ∈ abscissas runs := List.mem_flatMap.mpr ⟨r,hr,hx⟩
  have nonempty : abscissas runs ≠ [] := by intro h; simp [h] at mem
  rw [List.max?_eq_some_max nonempty]
  exact List.le_max_of_mem mem

private theorem check_oriented_contraction (valid : s.Valid) :
    ∃ runs, word runs = word (s.before ++ [s.entry]) ++ word (s.exit :: s.after) ∧ check runs = true := by
  obtain ⟨bound,within⟩ := bounded_abscissas s.new
  exact ⟨orientRight s.new bound,(word_orientRight ..).trans (s.read_contracted valid),
    check_orientRight within (s.connections valid) (s.conditions valid) (by simp [new])⟩

end EastTurnPair

namespace EastTurnPair

private theorem east_not_mark (r : Run) : Junction.east ∉ markLetters r := by
  intro mem
  obtain ⟨⟨x,label⟩,_,eq⟩ := List.mem_map.mp mem
  cases label <;> cases eq

private theorem east_at_head {r : Run} {tail : List Run} {trailing : List Junction}
    (reads : word (r :: tail) = .east :: trailing) :
    ∃ b after, tail = b :: after ∧ r.marks = [] ∧ b.height < r.height ∧ word (b :: after) = trailing := by
  have unmarked : markLetters r = [] := by
    cases tags : markLetters r with
    | nil => rfl
    | cons j js =>
      rw [word_suffix,tags,List.cons_append] at reads
      exact (east_not_mark r (by rw [tags,← (List.cons.inj reads).1]; exact List.mem_cons_self)).elim
  cases tail with
  | nil => simp [word_suffix,unmarked,suffixWord,adjacentPairs] at reads
  | cons b after =>
    rw [word_cons_two,unmarked,List.nil_append] at reads
    obtain ⟨tag,same⟩ := List.cons.inj reads
    refine ⟨b,after,rfl,List.map_eq_nil_iff.mp unmarked,?_,same⟩
    simpa [turnLetter,ite_eq_left_iff] using tag

private theorem locate_east {runs : List Run} {leading tail : List Junction}
    (reads : word runs = leading ++ .east :: tail) :
    ∃ pre a b post, runs = pre ++ a :: b :: post ∧ word (pre ++ [a]) = leading ∧
      b.height < a.height ∧ word (b :: post) = tail := by
  induction runs generalizing leading with
  | nil => simp [word] at reads
  | cons r rest ih =>
    cases rest with
    | nil =>
      have contradiction := east_not_mark r
      rw [show markLetters r = word [r] by simp [word,markLetters],reads] at contradiction
      simp at contradiction
    | cons q next =>
      rw [word_cons_two] at reads
      rcases List.append_eq_append_iff.mp reads with ⟨extra,lead,body⟩ | ⟨extra,lead,body⟩
      · cases extra with
        | nil =>
          obtain ⟨tag,same⟩ := List.cons.inj body
          exact ⟨[],r,q,next,rfl,by simpa [word,markLetters] using lead.symm,
            by simpa [turnLetter,ite_eq_left_iff] using tag,same⟩
        | cons j more =>
          obtain ⟨tag,remaining⟩ := List.cons.inj body
          obtain ⟨pre,a,b,post,shape,first,down,last⟩ := ih remaining
          refine ⟨r :: pre,a,b,post,congrArg (r :: ·) shape,?_,down,last⟩
          have head : (pre ++ [a]).headD a = q := by
            have eq := congrArg (fun rs : List Run => rs.headD a) shape
            cases pre <;> simpa using eq.symm
          have step : word (r :: (pre ++ [a])) = markLetters r ++ turnLetter r q :: word (pre ++ [a]) := by
            cases pre with
            | nil => simpa only [List.nil_append,List.headD_cons] using (head ▸ (word_cons_two r a []))
            | cons p ps =>
              simp only [List.cons_append,List.headD_cons] at head ⊢
              rw [← head,word_cons_two]
          simp only [List.cons_append,step,first,tag,lead]
      · cases extra with
        | nil =>
          obtain ⟨tag,same⟩ := List.cons.inj body
          exact ⟨[],r,q,next,rfl,by simpa [word,markLetters] using lead,
            by simpa [turnLetter,ite_eq_left_iff] using tag.symm,same.symm⟩
        | cons j more =>
          obtain ⟨tag,_⟩ := List.cons.inj body
          exact (east_not_mark r (by simp [lead,tag])).elim

variable (s : EastTurnPair)

private theorem reflect_valid (path : RunConnections s.old) (conditions : RunConditions s.old)
    (firstDown : s.emptyRun.height < s.entry.height) (secondDown : s.exit.height < s.emptyRun.height)
    (unmarked : s.emptyRun.marks = []) (backward : s.entry.forward = false) :
    ∃ t : EastTurnPair, t.Valid ∧
      word (t.before ++ [t.entry]) = word (s.before ++ [s.entry]) ∧
      word (t.exit :: t.after) = word (s.exit :: s.after) := by
  obtain ⟨bound,within⟩ := bounded_abscissas s.old
  let reflect := Run.reindex (fun x => bound-x) id
  let t : EastTurnPair := ⟨s.before.map reflect,reflect s.entry,reflect s.emptyRun,reflect s.exit,s.after.map reflect⟩
  have refOld : t.old = s.old.map reflect := by simp [t,old]
  obtain ⟨refPath,refConditions⟩ := reflect_horizontal_conditions within path conditions
  have start := within s.entry s.entry_mem s.entry.start (by simp [Run.points])
  have finish := within s.entry s.entry_mem s.entry.finish (by simp [Run.points])
  have ne := s.entry.start_ne_finish (List.all_eq_true.mp conditions.ordered s.entry s.entry_mem)
  have back : s.entry.finish ≤ s.entry.start := by simpa [Run.forward] using backward
  have forward : t.entry.forward = true := by
    simpa [t,reflect,Run.forward,Run.reindex] using (show bound-s.entry.start < bound-s.entry.finish by omega)
  refine ⟨t,⟨refOld ▸ refPath,refOld ▸ refConditions,forward,firstDown,secondDown,?_⟩,?_,?_⟩
  · simp [t,reflect,Run.reindex,unmarked]
  · simpa [t,reflect] using word_reflect_horizontal (s.before ++ [s.entry]) bound
  · exact word_reflect_horizontal (s.exit :: s.after) bound

end EastTurnPair

/-- An adjacent pair of east turns can be removed from any checked ray diagram. -/
theorem exists_check_contract_east_pair {runs : List Run} {leading trailing : List Junction}
    (reads : word runs = leading ++ .east :: .east :: trailing) (checked : check runs = true) :
    ∃ newRuns, word newRuns = leading ++ trailing ∧ check newRuns = true := by
  open EastTurnPair in
  obtain ⟨pre,a,b,post,shape,leadingWord,ab,rest⟩ := locate_east reads
  obtain ⟨c,after,rfl,unmarked,bc,suffix⟩ := east_at_head rest
  let s : EastTurnPair := ⟨pre,a,b,c,after⟩
  have oldChecked : check s.old = true := by simpa only [s,old,shape] using checked
  have path := RunConnections.of_check oldChecked
  have conditions := RunConditions.of_check oldChecked
  cases heading : s.entry.forward
  · obtain ⟨t,valid,left,right⟩ := s.reflect_valid path conditions ab bc unmarked heading
    rw [← leadingWord,← suffix,← left,← right]
    exact t.check_oriented_contraction valid
  · rw [← leadingWord,← suffix]
    exact s.check_oriented_contraction ⟨path,conditions,heading,ab,bc,unmarked⟩

/-- Any adjacent pair of equal east/west turns can be removed from a
checked ray diagram. Reverse the traversal to treat a west pair. -/
theorem exists_check_contract_turn_pair {runs : List Run} {leading trailing : List Junction} (east : Bool)
    (reads : word runs = leading ++ (if east then .east else .west) ::
       (if east then .east else .west) :: trailing) (checked : check runs = true) :
    ∃ newRuns, word newRuns = leading ++ trailing ∧ check newRuns = true := by
  cases east
  · obtain ⟨backwards,backwardWord,backwardCheck⟩ := exists_check_reverseWord checked
    have reversed : word backwards = reverseWord trailing ++ .east :: .east :: reverseWord leading := by
      simpa [reads,reverseWord_append,reverseWord,Junction.reverseTurn,List.append_assoc] using backwardWord
    obtain ⟨short,shortWord,shortCheck⟩ := exists_check_contract_east_pair reversed backwardCheck
    obtain ⟨result,resultWord,resultCheck⟩ := exists_check_reverseWord shortCheck
    exact ⟨result,by simpa only [shortWord,reverseWord_append,reverseWord_reverseWord] using resultWord,resultCheck⟩
  · exact exists_check_contract_east_pair reads checked

end MapFolding.RayDiagram

namespace MapFolding.GluingCandidate

/-- Inserting or deleting an adjacent pair of equal turns preserves
acceptance by Morgan's cached solver. -/
theorem solveWordCached_turn_pair_iff (leading trailing : List Junction) (east : Bool) :
    solveWordCached (leading ++ (if east then .east else .west) ::
      (if east then .east else .west) :: trailing) = true ↔
      solveWordCached (leading ++ trailing) = true := by
  refine ⟨?_,solveWordCached_insert_turn_pair leading trailing east⟩
  intro accepted
  obtain ⟨runs,reads,checked⟩ := (AcceptedGap.solveWordCached_iff_diagram _).mp accepted
  exact (AcceptedGap.solveWordCached_iff_diagram _).mpr
    (RayDiagram.exists_check_contract_turn_pair east reads checked)

end MapFolding.GluingCandidate
