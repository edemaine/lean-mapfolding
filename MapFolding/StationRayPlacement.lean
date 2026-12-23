import MapFolding.MatchedVisiblePromotion
import MapFolding.PromotionPrefixBalance

/-! Restore rays using matches in the parts of a gap separated by stations. -/

namespace MapFolding.RayDiagram

open RayMatching

/-- The visible markers in increasing horizontal coordinate. -/
def visibleFromLeft (runs : List Run) (r : Run) (lo hi : Nat) : List Mark :=
  if r.forward then visibleInTraversalOrder runs r lo hi
  else (visibleInTraversalOrder runs r lo hi).reverse

theorem mem_visibleFromLeft {runs : List Run} {r : Run} {lo hi : Nat} {m : Mark} :
    m ∈ visibleFromLeft runs r lo hi ↔
      ∃ s ∈ runs, m ∈ s.marks ∧ lo < m.1 ∧ m.1 < hi ∧ visible runs s r m.1 = true := by
  cases dir : r.forward <;>
    simp only [visibleFromLeft,dir,ite_true,ite_false,Bool.false_eq_true,List.mem_reverse,
      mem_visibleInTraversalOrder]

theorem sorted_visibleFromLeft {runs : List Run} (checked : check runs = true)
    (r : Run) (lo hi : Nat) : (visibleFromLeft runs r lo hi).Pairwise (fun m n => m.1 < n.1) := by
  have sorted := sorted_visibleInTraversalOrder checked r lo hi
  cases dir : r.forward <;>
    simpa only [visibleFromLeft,dir,ite_true,ite_false,Bool.false_eq_true,List.pairwise_reverse]
      using sorted

/-- A cut with no visible marker partitions the visible sequence in coordinate order. -/
theorem visibleFromLeft.split {runs : List Run} (checked : check runs = true)
    (r : Run) {lo x hi : Nat} (left : lo ≤ x) (right : x ≤ hi)
    (fresh : ∀ m ∈ visibleFromLeft runs r lo hi, m.1 ≠ x) :
    visibleFromLeft runs r lo hi = visibleFromLeft runs r lo x ++ visibleFromLeft runs r x hi := by
  have increasing := sorted_visibleFromLeft checked r lo hi
  have joined : (visibleFromLeft runs r lo x ++ visibleFromLeft runs r x hi).Pairwise
      (fun m n => m.1 < n.1) := by
    refine List.pairwise_append.mpr
      ⟨sorted_visibleFromLeft checked r lo x,sorted_visibleFromLeft checked r x hi,?_⟩
    intro m hm n hn
    obtain ⟨_,_,_,_,before,_⟩ := mem_visibleFromLeft.mp hm
    obtain ⟨_,_,_,after,_,_⟩ := mem_visibleFromLeft.mp hn
    exact before.trans after
  have unique {marks : List Mark} (order : marks.Pairwise (fun m n => m.1 < n.1)) :
      marks.Nodup := order.imp (fun h equal => h.ne (congrArg Prod.fst equal))
  apply List.Perm.eq_of_pairwise (fun _ _ _ _ lt gt => (lt.not_gt gt).elim) increasing joined
  apply (List.perm_ext_iff_of_nodup (unique increasing) (unique joined)).mpr
  intro m
  constructor
  · intro mem
    have away := fresh m mem
    obtain ⟨s,sm,mark,low,high,sees⟩ := mem_visibleFromLeft.mp mem
    rcases lt_or_gt_of_ne away with before | after
    · exact List.mem_append_left _ (mem_visibleFromLeft.mpr ⟨s,sm,mark,low,before,sees⟩)
    · exact List.mem_append_right _ (mem_visibleFromLeft.mpr ⟨s,sm,mark,after,high,sees⟩)
  · intro mem
    rcases List.mem_append.mp mem with first | last
    · obtain ⟨s,sm,mark,low,high,sees⟩ := mem_visibleFromLeft.mp first
      exact mem_visibleFromLeft.mpr ⟨s,sm,mark,low,high.trans_le right,sees⟩
    · obtain ⟨s,sm,mark,low,high,sees⟩ := mem_visibleFromLeft.mp last
      exact mem_visibleFromLeft.mpr ⟨s,sm,mark,left.trans_lt low,high,sees⟩

private theorem filter_before_of_increasing (marks : List Mark)
    (sorted : marks.Pairwise fun m n => m.1 < n.1) (x : Nat) :
    (marks.filter fun m => m.1 < x) ++ (marks.filter fun m => !decide (m.1 < x)) = marks := by
  induction marks with
  | nil => rfl
  | cons m rest ih =>
    obtain ⟨later,restSorted⟩ := List.pairwise_cons.mp sorted
    by_cases before : m.1 < x
    · simp only [List.filter_cons,decide_eq_true before,Bool.not_true,ite_true,Bool.false_eq_true,
        ite_false,List.cons_append,ih restSorted]
    · have none : (rest.filter fun n => n.1 < x) = [] := List.filter_eq_nil_iff.mpr
        (fun n mem hit => before ((later n mem).trans (decide_eq_true_eq.mp hit)))
      have all : (rest.filter fun n => !decide (n.1 < x)) = rest := List.filter_eq_self.mpr
        (fun n mem => by simp [not_lt_of_ge ((Nat.le_of_not_gt before).trans (later n mem).le)])
      simp only [List.filter_cons,decide_eq_false before,Bool.not_false,Bool.false_eq_true,ite_true,
        ite_false,none,all,List.nil_append]

private theorem visibleFromLeft.filter_split {runs : List Run} (checked : check runs = true)
    (r : Run) {lo x hi : Nat} (left : lo ≤ x) (right : x ≤ hi)
    (fresh : ∀ m ∈ visibleFromLeft runs r lo hi, m.1 ≠ x) :
    ((visibleFromLeft runs r lo hi).filter fun m => m.1 < x) = visibleFromLeft runs r lo x ∧
    ((visibleFromLeft runs r lo hi).filter fun m => !decide (m.1 < x)) = visibleFromLeft runs r x hi := by
  rw [visibleFromLeft.split checked r left right fresh,List.filter_append,List.filter_append]
  have leftMem (m : Mark) (mem : m ∈ visibleFromLeft runs r lo x) : m.1 < x := by
    obtain ⟨_,_,_,_,before,_⟩ := mem_visibleFromLeft.mp mem
    exact before
  have rightMem (m : Mark) (mem : m ∈ visibleFromLeft runs r x hi) : x < m.1 := by
    obtain ⟨_,_,_,after,_,_⟩ := mem_visibleFromLeft.mp mem
    exact after
  have a : ((visibleFromLeft runs r lo x).filter fun m => m.1 < x) = visibleFromLeft runs r lo x :=
    List.filter_eq_self.mpr (fun _ mem => decide_eq_true (leftMem _ mem))
  have b : ((visibleFromLeft runs r x hi).filter fun m => m.1 < x) = [] :=
    List.filter_eq_nil_iff.mpr (fun m mem hit => (rightMem m mem).not_gt (decide_eq_true_eq.mp hit))
  have c : ((visibleFromLeft runs r lo x).filter fun m => !decide (m.1 < x)) = [] :=
    List.filter_eq_nil_iff.mpr (fun m mem => by simp [leftMem m mem])
  have d : ((visibleFromLeft runs r x hi).filter fun m => !decide (m.1 < x)) = visibleFromLeft runs r x hi :=
    List.filter_eq_self.mpr (fun m mem => by simp [not_lt_of_ge (rightMem m mem).le])
  rw [a,b,c,d,List.append_nil,List.nil_append]
  exact ⟨rfl,rfl⟩

/-- Join three local matches while retaining the exact positions of the
chosen markers. Signed boundary contributions may pass through either
station. The selected prefix at each station is the corresponding prefix
of the proposed insertion. -/
theorem exists_visible_ray_placement_across_two_cuts
    {runs : List Run} (checked : check runs = true) (r : Run)
    {lo x y hi : Nat} (loX : lo ≤ x) (xy : x ≤ y) (yHi : y ≤ hi)
    (freshX : ∀ m ∈ visibleFromLeft runs r lo hi, m.1 ≠ x)
    (freshY : ∀ m ∈ visibleFromLeft runs r lo hi, m.1 ≠ y)
    {first middle last : List Ray} (nonempty : first ++ middle ++ last ≠ [])
    {carryX carryY : Int}
    (fitFirst : Arrangable 0 carryX first ((visibleFromLeft runs r lo x).map Prod.snd))
    (fitMiddle : Arrangable (-carryX) carryY middle ((visibleFromLeft runs r x y).map Prod.snd))
    (fitLast : Arrangable (-carryY) 0 last ((visibleFromLeft runs r y hi).map Prod.snd)) :
    ∃ added, added.map Prod.snd = (if r.forward then first ++ middle ++ last else (first ++ middle ++ last).reverse) ∧
      VisibleRayPlacement runs r lo hi added ∧
      balanceWhere (fun m => m.1 < x) added = balance first ∧
      balanceWhere (fun m => m.1 < y) added = balance (first ++ middle) := by
  let bottom := visibleFromLeft runs r lo hi
  let lower := visibleFromLeft runs r lo x
  let center := visibleFromLeft runs r x y
  let upper := visibleFromLeft runs r y hi
  have restIncluded : visibleFromLeft runs r x hi ⊆ bottom := by
    intro m mem
    obtain ⟨s,sm,mark,lo,high,sees⟩ := mem_visibleFromLeft.mp mem
    exact mem_visibleFromLeft.mpr ⟨s,sm,mark,loX.trans_lt lo,high,sees⟩
  have whole : bottom = lower ++ center ++ upper := by
    rw [List.append_assoc,← visibleFromLeft.split checked r xy yHi (fun m hm => freshY m (restIncluded hm))]
    exact visibleFromLeft.split checked r loX (xy.trans yHi) freshX
  obtain ⟨a,readsA,matchA⟩ := fitFirst.positionedMatch lower rfl
  obtain ⟨b,readsB,matchB⟩ := fitMiddle.positionedMatch center rfl
  obtain ⟨c,readsC,matchC⟩ := fitLast.positionedMatch upper rfl
  let chosen := a ++ b ++ c
  have positioned : PositionedMatch 0 0 chosen bottom := by
    rw [whole]
    exact (matchA.append matchB).append matchC
  have reads : chosen.map Prod.snd = first ++ middle ++ last := by
    simp only [chosen,List.map_append,readsA,readsB,readsC]
  have chosenNonempty : chosen ≠ [] := by
    intro empty
    apply nonempty
    rw [empty,List.map_nil] at reads
    exact reads.symm
  have aLow (m : Mark) (mem : m ∈ a) : m.1 < x := by
    obtain ⟨_,_,_,_,high,_⟩ := mem_visibleFromLeft.mp (matchA.sublist.subset mem)
    exact high
  have bBetween (m : Mark) (mem : m ∈ b) : x < m.1 ∧ m.1 < y := by
    obtain ⟨_,_,_,left,right,_⟩ := mem_visibleFromLeft.mp (matchB.sublist.subset mem)
    exact ⟨left,right⟩
  have cHigh (m : Mark) (mem : m ∈ c) : y < m.1 := by
    obtain ⟨_,_,_,low,_,_⟩ := mem_visibleFromLeft.mp (matchC.sublist.subset mem)
    exact low
  have filterX : (chosen.filter fun m => m.1 < x) = a := by
    have aAll : (a.filter fun m => m.1 < x) = a := List.filter_eq_self.mpr
      (fun m mem => decide_eq_true (aLow m mem))
    have bNone : (b.filter fun m => m.1 < x) = [] := List.filter_eq_nil_iff.mpr
      (fun m mem h => (bBetween m mem).1.not_gt (decide_eq_true_eq.mp h))
    have cNone : (c.filter fun m => m.1 < x) = [] := List.filter_eq_nil_iff.mpr
      (fun m mem h => (lt_of_le_of_lt xy (cHigh m mem)).not_gt (decide_eq_true_eq.mp h))
    simp only [chosen,List.filter_append,aAll,bNone,cNone,List.append_nil]
  have filterY : (chosen.filter fun m => m.1 < y) = a ++ b := by
    have aAll : (a.filter fun m => m.1 < y) = a := List.filter_eq_self.mpr
      (fun m mem => decide_eq_true ((aLow m mem).trans_le xy))
    have bAll : (b.filter fun m => m.1 < y) = b := List.filter_eq_self.mpr
      (fun m mem => decide_eq_true ((bBetween m mem).2))
    have cNone : (c.filter fun m => m.1 < y) = [] := List.filter_eq_nil_iff.mpr
      (fun m mem h => (cHigh m mem).not_gt (decide_eq_true_eq.mp h))
    simp only [chosen,List.filter_append,aAll,bAll,cNone,List.append_nil]
  have place := positioned.balances (sorted_visibleFromLeft checked r lo hi)
  refine ⟨if r.forward then chosen else chosen.reverse,?_,?_,?_,?_⟩
  · cases dir : r.forward <;>
      simp only [ite_true,ite_false,Bool.false_eq_true,reads,List.map_reverse]
  · cases dir : r.forward
    · have sub : chosen.reverse.Sublist (visibleInTraversalOrder runs r lo hi) := by
        simpa only [bottom,visibleFromLeft,dir,Bool.false_eq_true,ite_false,List.reverse_reverse]
          using positioned.sublist.reverse
      have revNonempty : chosen.reverse ≠ [] := fun eq => chosenNonempty (List.reverse_eq_nil_iff.mp eq)
      simpa only [VisibleRayPlacement,bottom,visibleFromLeft,dir,Bool.false_eq_true,ite_false,
        List.reverse_reverse] using
          (show chosen.reverse ≠ [] ∧ chosen.reverse.Sublist (visibleInTraversalOrder runs r lo hi) ∧
            BoundaryBalances 0 0 chosen bottom ∧
            ∀ pair ∈ chosen.zip chosen.tail, gapBalance pair.1.1 pair.2.1 bottom = 0 from
            ⟨revNonempty,sub,place⟩)
    · simpa only [VisibleRayPlacement,bottom,visibleFromLeft,dir,ite_true] using
        (show chosen ≠ [] ∧ chosen.Sublist bottom ∧ BoundaryBalances 0 0 chosen bottom ∧
          ∀ pair ∈ chosen.zip chosen.tail, gapBalance pair.1.1 pair.2.1 bottom = 0 from
          ⟨chosenNonempty,positioned.sublist,place⟩)
  · cases dir : r.forward <;>
      simp only [ite_true,ite_false,Bool.false_eq_true,balanceWhere,List.filter_reverse,
        List.map_reverse,balance_reverse,filterX,readsA]
  · cases dir : r.forward <;>
      simp only [ite_true,ite_false,Bool.false_eq_true,balanceWhere,List.filter_reverse,
        List.map_reverse,balance_reverse,filterY,List.map_append,readsA,readsB]

private theorem VisibleRayPlacement.positionedMatch {runs : List Run} {r : Run} {lo hi : Nat}
    {added : List Mark} (placed : VisibleRayPlacement runs r lo hi added) (checked : check runs = true) :
    PositionedMatch 0 0 (if r.forward then added else added.reverse) (visibleFromLeft runs r lo hi) := by
  obtain ⟨_,sub,ends,gaps⟩ := placed
  apply PositionedMatch.of_balances (sorted_visibleFromLeft checked r lo hi)
  · cases dir : r.forward
    · simpa only [visibleFromLeft,dir,Bool.false_eq_true,ite_false] using sub.reverse
    · simpa only [visibleFromLeft,dir,ite_true] using sub
  · exact ends
  · exact gaps

/-- Match a proposed insertion in the three parts delimited by two
stations. The fixed prefixes of the inserted word must each balance.
The underlying visible prefixes may have arbitrary signed balances. -/
def StationCutMatch (runs : List Run) (r : Run) (lo hi s t : Nat) (rays : List Ray) : Prop :=
  let x := min hi (max lo (min s t))
  let y := min hi (max lo (max s t))
  ∃ (first middle last : List Ray) (carryX carryY : Int),
    rays = (if r.forward then first ++ middle ++ last else (first ++ middle ++ last).reverse) ∧
    balance first = 0 ∧ balance (first ++ middle) = 0 ∧
    Arrangable 0 carryX first ((visibleFromLeft runs r lo x).map Prod.snd) ∧
    Arrangable (-carryX) carryY middle ((visibleFromLeft runs r x y).map Prod.snd) ∧
    Arrangable (-carryY) 0 last ((visibleFromLeft runs r y hi).map Prod.snd)

private theorem visibleFromLeft.avoids_cut {runs : List Run} (checked : check runs = true)
    {r : Run} {lo hi z : Nat} (loHi : lo ≤ hi) (station : z ∈ stationAbscissas runs)
    {m : Mark} (mem : m ∈ visibleFromLeft runs r lo hi) :
    m.1 ≠ min hi (max lo z) := by
  obtain ⟨a,am,mark,left,right,_⟩ := mem_visibleFromLeft.mp mem
  by_cases below : z ≤ lo
  · simpa only [max_eq_left below,min_eq_right loHi] using left.ne'
  by_cases above : hi ≤ z
  · have hz : lo ≤ z := loHi.trans above
    simpa only [max_eq_right hz,min_eq_left above] using right.ne
  · have hz : lo ≤ z := (Nat.lt_of_not_ge below).le
    have hhi : z ≤ hi := (Nat.lt_of_not_ge above).le
    simpa only [max_eq_right hz,min_eq_right hhi] using
      mark_avoids_station_of_check checked am mark station

theorem StationCutMatch.exists_placement {runs : List Run} {r : Run} {lo hi s t : Nat}
    {rays : List Ray} (fits : StationCutMatch runs r lo hi s t rays)
    (checked : check runs = true) (loHi : lo ≤ hi) (nonempty : rays ≠ [])
    (stationS : s ∈ stationAbscissas runs) (stationT : t ∈ stationAbscissas runs) :
    ∃ added, added.map Prod.snd = rays ∧ VisibleRayPlacement runs r lo hi added ∧
      balanceWhere (fun m => m.1 < s) added = 0 ∧ balanceWhere (fun m => m.1 < t) added = 0 := by
  let clamp := fun z => min hi (max lo z)
  let x := clamp (min s t)
  let y := clamp (max s t)
  have cutsFresh (z : Nat) (station : z ∈ stationAbscissas runs)
      (m : Mark) (mem : m ∈ visibleFromLeft runs r lo hi) : m.1 ≠ clamp z :=
    visibleFromLeft.avoids_cut checked loHi station mem
  have lowerStation : min s t ∈ stationAbscissas runs := by
    rcases Nat.le_total s t with st | ts
    · rwa [min_eq_left st]
    · rwa [min_eq_right ts]
  have upperStation : max s t ∈ stationAbscissas runs := by
    rcases Nat.le_total s t with st | ts
    · rwa [max_eq_right st]
    · rwa [max_eq_left ts]
  have loX : lo ≤ x := le_min loHi (Nat.le_max_left _ _)
  have xy : x ≤ y := min_le_min_left _ (max_le_max_left _ ((Nat.min_le_left _ _).trans (Nat.le_max_left _ _)))
  have yHi : y ≤ hi := Nat.min_le_left _ _
  obtain ⟨first,middle,last,carryX,carryY,reads,leftZero,bothZero,fitFirst,fitMid,fitLast⟩ := fits
  have hasMarks : first ++ middle ++ last ≠ [] := by
    intro empty
    apply nonempty
    rw [reads,empty,List.reverse_nil,ite_self]
  obtain ⟨added,labels,placed,prefixX,prefixY⟩ :=
    exists_visible_ray_placement_across_two_cuts checked r loX xy yHi
      (cutsFresh _ lowerStation) (cutsFresh _ upperStation) hasMarks fitFirst fitMid fitLast
  have inGap (m : Mark) (mem : m ∈ added) : lo < m.1 ∧ m.1 < hi := by
    obtain ⟨_,_,_,lower,upper,_⟩ := mem_visibleInTraversalOrder.mp (placed.2.1.subset mem)
    exact ⟨lower,upper⟩
  have prefixAt (z : Nat) :
      balanceWhere (fun m => m.1 < z) added = balanceWhere (fun m => m.1 < clamp z) added := by
    unfold balanceWhere
    congr 2
    apply List.filter_congr
    intro m mem
    have ⟨lower,upper⟩ := inGap m mem
    apply Bool.eq_iff_iff.mpr
    simp only [clamp,decide_eq_true_eq,Nat.min_def,Nat.max_def]
    split_ifs <;> omega
  rw [← reads] at labels
  refine ⟨added,labels,placed,?_⟩
  have lx := prefixX.trans leftZero
  have ly := prefixY.trans bothZero
  rw [prefixAt s,prefixAt t]
  rcases Nat.le_total s t with st | ts
  · simpa only [x,y,min_eq_left st,max_eq_right st] using And.intro lx ly
  · simpa only [x,y,min_eq_right ts,max_eq_left ts] using And.intro ly lx

/-- A placement whose selected prefixes balance restricts to signed
matches on the three station intervals. -/
theorem StationCutMatch.of_placement {runs : List Run} {r : Run} {lo hi s t : Nat}
    {rays : List Ray} {added : List Mark} (checked : check runs = true) (loHi : lo ≤ hi)
    (placed : VisibleRayPlacement runs r lo hi added) (labels : added.map Prod.snd = rays)
    (stationS : s ∈ stationAbscissas runs) (stationT : t ∈ stationAbscissas runs)
    (zeroS : balanceWhere (fun m => m.1 < s) added = 0) (zeroT : balanceWhere (fun m => m.1 < t) added = 0) :
    StationCutMatch runs r lo hi s t rays := by
  let clamp := fun z => min hi (max lo z)
  let x := clamp (min s t)
  let y := clamp (max s t)
  let bottom := visibleFromLeft runs r lo hi
  let rest := visibleFromLeft runs r x hi
  let chosen := if r.forward then added else added.reverse
  have positioned : PositionedMatch 0 0 chosen bottom := placed.positionedMatch checked
  have sortedBottom := sorted_visibleFromLeft checked r lo hi
  have sortedChosen := sortedBottom.sublist positioned.sublist
  have cutsFresh (z : Nat) (station : z ∈ stationAbscissas runs)
      (m : Mark) (mem : m ∈ bottom) : m.1 ≠ clamp z :=
    visibleFromLeft.avoids_cut checked loHi station mem
  have lowerStation : min s t ∈ stationAbscissas runs := by
    rcases Nat.le_total s t with st | ts
    · rwa [min_eq_left st]
    · rwa [min_eq_right ts]
  have upperStation : max s t ∈ stationAbscissas runs := by
    rcases Nat.le_total s t with st | ts
    · rwa [max_eq_right st]
    · rwa [max_eq_left ts]
  have loX : lo ≤ x := le_min loHi (Nat.le_max_left _ _)
  have xy : x ≤ y := min_le_min_left _ (max_le_max_left _ ((Nat.min_le_left _ _).trans (Nat.le_max_left _ _)))
  have yHi : y ≤ hi := Nat.min_le_left _ _
  have partitionX := visibleFromLeft.filter_split checked r loX (xy.trans yHi) (cutsFresh _ lowerStation)
  have restSub : rest ⊆ bottom := by
    intro m mem
    change m ∈ visibleFromLeft runs r x hi at mem
    rw [← partitionX.2] at mem
    exact (List.mem_filter.mp mem).1
  have partitionY :=
    visibleFromLeft.filter_split checked r xy yHi (fun m hm => cutsFresh _ upperStation m (restSub hm))
  let first := chosen.filter fun m => m.1 < x
  let tail := chosen.filter fun m => !decide (m.1 < x)
  let middle := tail.filter fun m => m.1 < y
  let last := tail.filter fun m => !decide (m.1 < y)
  obtain ⟨carryX,before,after⟩ := positioned.split sortedBottom x
  rw [partitionX.1] at before
  rw [partitionX.2] at after
  obtain ⟨carryY,between,final⟩ := after.split (sorted_visibleFromLeft checked r x hi) y
  rw [partitionY.1] at between
  rw [partitionY.2] at final
  have firstTail : first ++ tail = chosen := filter_before_of_increasing chosen sortedChosen x
  have tailSplit : middle ++ last = tail :=
    filter_before_of_increasing tail (sortedChosen.sublist List.filter_sublist) y
  have joins : first ++ middle ++ last = chosen := by rw [List.append_assoc,tailSplit,firstTail]
  have beforeY : (chosen.filter fun m => m.1 < y) = first ++ middle := by
    rw [← firstTail,List.filter_append]
    have firstAll : (first.filter fun m => m.1 < y) = first :=
      List.filter_eq_self.mpr (fun _ mem => decide_eq_true
        ((decide_eq_true_eq.mp (List.mem_filter.mp mem).2).trans_le xy))
    rw [firstAll]
  have prefixAt (z : Nat) :
      balanceWhere (fun m => m.1 < clamp z) chosen = balanceWhere (fun m => m.1 < z) added := by
    have same (m : Mark) (mem : m ∈ added) : decide (m.1 < clamp z) = decide (m.1 < z) := by
      obtain ⟨_,_,_,lower,upper,_⟩ := mem_visibleInTraversalOrder.mp (placed.2.1.subset mem)
      apply Bool.eq_iff_iff.mpr
      simp only [clamp,decide_eq_true_eq,Nat.min_def,Nat.max_def]
      split_ifs <;> omega
    have cutEq := List.filter_congr same
    cases dir : r.forward
    · simp only [chosen,dir,Bool.false_eq_true,ite_false,balanceWhere,List.filter_reverse,
        List.map_reverse,balance_reverse,cutEq]
    · simp only [chosen,dir,ite_true,balanceWhere,cutEq]
  have cutBalances : balanceWhere (fun m => m.1 < x) chosen = 0 ∧
      balanceWhere (fun m => m.1 < y) chosen = 0 := by
    rcases Nat.le_total s t with st | ts
    · simpa only [x,y,min_eq_left st,max_eq_right st] using
        And.intro ((prefixAt s).trans zeroS) ((prefixAt t).trans zeroT)
    · simpa only [x,y,min_eq_right ts,max_eq_left ts] using
        And.intro ((prefixAt t).trans zeroT) ((prefixAt s).trans zeroS)
  refine ⟨first.map Prod.snd,middle.map Prod.snd,last.map Prod.snd,carryX,carryY,?_,cutBalances.1,?_,
    before.arrangable,between.arrangable,final.arrangable⟩
  · simp only [← List.map_append,joins,← labels]
    cases dir : r.forward <;>
      simp only [chosen,dir,ite_true,ite_false,Bool.false_eq_true,List.map_reverse,List.reverse_reverse]
  · simpa only [balanceWhere,beforeY,List.map_append] using cutBalances.2

/-- The three local checks describe exactly the placements whose inserted
prefixes balance at both stations. -/
theorem stationCutMatch_iff_exists_placement {runs : List Run} (checked : check runs = true)
    {r : Run} {lo hi s t : Nat} (loHi : lo ≤ hi) {rays : List Ray} (nonempty : rays ≠ [])
    (stationS : s ∈ stationAbscissas runs) (stationT : t ∈ stationAbscissas runs) :
    StationCutMatch runs r lo hi s t rays ↔
      ∃ added, added.map Prod.snd = rays ∧ VisibleRayPlacement runs r lo hi added ∧
        balanceWhere (fun m => m.1 < s) added = 0 ∧ balanceWhere (fun m => m.1 < t) added = 0 := by
  constructor
  · intro fits
    exact fits.exists_placement checked loHi nonempty stationS stationT
  · rintro ⟨added,labels,placed,zeroS,zeroT⟩
    exact StationCutMatch.of_placement checked loHi placed labels stationS stationT zeroS zeroT

end MapFolding.RayDiagram
