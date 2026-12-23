import MapFolding.RayMarkerPromotion

/-! Zero prefix balances at the intervening stations suffice for promotion. -/

namespace MapFolding.RayDiagram

open RayMatching

private theorem balanceWhere_partition (marks : List Mark) (p q : Mark → Bool) :
    balanceWhere q marks =
      balanceWhere q (marks.filter p) + balanceWhere q (marks.filter fun m => !p m) := by
  induction marks with
  | nil => rfl
  | cons m rest ih =>
    have count (xs : List Mark) :
        balanceWhere q (m :: xs) = if q m then m.2.turn + balanceWhere q xs else balanceWhere q xs := by
      cases hit : q m <;> simp [balanceWhere,hit,balance]
    rw [count rest]
    cases keep : p m <;> cases hit : q m <;>
      simp only [List.filter_cons,keep,hit,Bool.not_false,Bool.not_true,Bool.false_eq_true,ite_true,ite_false,count] <;> omega

private theorem balanceWhere_left_filter (marks : List Mark) (x y : Nat) :
    balanceWhere (fun m => m.1 < y) (marks.filter fun m => m.1 < x) =
      balanceWhere (fun m => m.1 < min x y) marks := by
  unfold balanceWhere
  rw [List.filter_filter]
  congr 2
  apply List.filter_congr
  intro m _
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true,decide_eq_true_eq]
  omega

theorem MarkerSupportSpans.of_nonzero_prefix {added : List Mark} {x : Nat}
    (balanced : balance (added.map Prod.snd) = 0)
    (unequal : balanceWhere (fun m => m.1 < x) added ≠ 0) :
    MarkerSupportSpans added x := by
  classical
  have left : ∃ m ∈ added, m.1 < x := by
    by_contra! absent
    have noLeft : (added.filter fun m => m.1 < x) = [] :=
      List.filter_eq_nil_iff.mpr (fun m mem => fun h => (Nat.not_lt_of_ge (absent m mem)) (decide_eq_true_eq.mp h))
    exact unequal (by simp only [balanceWhere,noLeft,List.map_nil,balance])
  have right : ∃ n ∈ added, x ≤ n.1 := by
    by_contra! absent
    have onlyLeft : (added.filter fun m => m.1 < x) = added :=
      List.filter_eq_self.mpr (fun m mem => decide_eq_true (absent m mem))
    exact unequal (by simpa only [balanceWhere,onlyLeft] using balanced)
  obtain ⟨m,hm,lo⟩ := left
  obtain ⟨n,hn,hi⟩ := right
  exact ⟨m,hm,n,hn,lo.le,hi⟩

theorem mark_avoids_station_of_check {runs : List Run} (checked : check runs = true)
    {s : Run} (mem : s ∈ runs) {m : Mark} (mark : m ∈ s.marks)
    {x : Nat} (station : x ∈ stationAbscissas runs) : m.1 ≠ x := by
  have simple := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp checked).1).1
  simp only [simpleCenterline,Bool.and_eq_true] at simple
  have avoid := List.all_eq_true.mp (List.all_eq_true.mp simple.2 s mem) m mark
  intro same
  have occurs : (stationAbscissas runs).contains x = true := List.contains_iff_mem.mpr station
  rw [same,occurs] at avoid
  contradiction

/-- A balanced promotion preserves all higher covered segments if the
selected rays balance separately between successive relevant stations. -/
theorem promotion_balance_above_of_zero_station_prefixes {runs : List Run} {r : Run}
    (checked : check runs = true) (rMem : r ∈ runs)
    {lo hi : Nat} (gap : (lo,hi) ∈ r.segments)
    (cuts : List Nat) (added : List Mark)
    (inGap : ∀ m ∈ added, lo < m.1 ∧ m.1 < hi)
    (balanced : balance (added.map Prod.snd) = 0)
    (fresh : ∀ x ∈ cuts, ∀ m ∈ added, m.1 ≠ x)
    (zero : ∀ x ∈ cuts, balanceWhere (fun m => m.1 < x) added = 0)
    (station : ∀ s ∈ runs, r.height < s.height →
      (MarkerSupportSpans added s.start → s.start ∈ cuts) ∧
      (MarkerSupportSpans added s.finish → s.finish ∈ cuts)) :
    PromotionBalanceAbove runs r added := by
  induction cuts generalizing added with
  | nil =>
    exact promotion_balance_above_of_clear_support checked rMem gap inGap balanced
      (fun s mem above =>
        ⟨fun h => List.not_mem_nil ((station s mem above).1 h),
          fun h => List.not_mem_nil ((station s mem above).2 h)⟩)
  | cons x cuts ih =>
    let p := fun m : Mark => decide (m.1 < x)
    let left := added.filter p
    let right := added.filter fun m => !p m
    have leftSub : left ⊆ added := fun _ mem => (List.mem_filter.mp mem).1
    have rightSub : right ⊆ added := fun _ mem => (List.mem_filter.mp mem).1
    have leftZero : balance (left.map Prod.snd) = 0 := zero x List.mem_cons_self
    have rightZero : balance (right.map Prod.snd) = 0 := by
      have partition := balanceWhere_partition added p (fun _ => true)
      have total : balance (added.map Prod.snd) = balance (left.map Prod.snd) + balance (right.map Prod.snd) := by
        simpa only [balanceWhere,List.filter_true,left,right] using partition
      omega
    have leftPrefix (y : Nat) (mem : y ∈ cuts) : balanceWhere (fun m => m.1 < y) left = 0 := by
      rw [balanceWhere_left_filter added x y]
      rcases Nat.le_total x y with before | after
      · rw [min_eq_left before]
        exact zero x List.mem_cons_self
      · rw [min_eq_right after]
        exact zero y (List.mem_cons_of_mem _ mem)
    have rightPrefix (y : Nat) (mem : y ∈ cuts) : balanceWhere (fun m => m.1 < y) right = 0 := by
      have partition := balanceWhere_partition added p (fun m => m.1 < y)
      change balanceWhere (fun m => m.1 < y) added =
        balanceWhere (fun m => m.1 < y) left + balanceWhere (fun m => m.1 < y) right at partition
      rw [zero y (List.mem_cons_of_mem _ mem),leftPrefix y mem] at partition
      omega
    have clearLeft : ¬ MarkerSupportSpans left x := by
      intro ⟨_,_,m,mem,_,hi⟩
      have inside : m.1 < x := decide_eq_true_eq.mp (List.mem_filter.mp mem).2
      exact (not_lt_of_ge hi) inside
    have clearRight : ¬ MarkerSupportSpans right x := by
      intro ⟨m,mem,_,_,lo,_⟩
      obtain ⟨old,side⟩ := List.mem_filter.mp mem
      have ge : x ≤ m.1 := Nat.le_of_not_gt (by simpa only [p,Bool.not_eq_true',decide_eq_false_iff_not] using side)
      exact (fresh x List.mem_cons_self m old) (Nat.le_antisymm lo ge)
    have dropCut {part : List Mark} (subset : part ⊆ added) (clear : ¬ MarkerSupportSpans part x)
        {y : Nat} (spans : MarkerSupportSpans part y) (keep : MarkerSupportSpans added y → y ∈ x :: cuts) :
        y ∈ cuts := by
      obtain ⟨m,hm,n,hn,lo,hi⟩ := spans
      have original : MarkerSupportSpans part y := ⟨m,hm,n,hn,lo,hi⟩
      exact (List.mem_cons.mp (keep ⟨m,subset hm,n,subset hn,lo,hi⟩)).resolve_left
        (fun eq => clear (eq ▸ original))
    have safe {part : List Mark} (subset : part ⊆ added) (clear : ¬ MarkerSupportSpans part x)
        (total : balance (part.map Prod.snd) = 0)
        (prefixZero : ∀ y ∈ cuts, balanceWhere (fun m => m.1 < y) part = 0) :
        PromotionBalanceAbove runs r part :=
      ih part (fun m hm => inGap m (subset hm)) total
        (fun y mem m hm => fresh y (List.mem_cons_of_mem _ mem) m (subset hm)) prefixZero
        (fun s mem above =>
          ⟨fun spans => dropCut subset clear spans (station s mem above).1,
            fun spans => dropCut subset clear spans (station s mem above).2⟩)
    intro s mem distinct a b segment covered
    rw [balanceWhere_partition added p, safe leftSub clearLeft leftZero leftPrefix s mem distinct a b segment covered,
      safe rightSub clearRight rightZero rightPrefix s mem distinct a b segment covered,Int.add_zero]

end MapFolding.RayDiagram
