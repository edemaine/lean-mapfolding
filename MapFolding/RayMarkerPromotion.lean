import MapFolding.RayPairInsertion

/-! Add markers to a run at existing lower rays that see the run. -/

namespace MapFolding.RayDiagram

open RayMatching

/-- Promoting a visible lower marker to the run it sees gives a match
on every lower run reached by the new marker. -/
theorem matches_of_visible_lower_mark {runs : List Run} (checked : check runs = true)
    {r source target : Run} (sourceMem : source ∈ runs) (targetMem : target ∈ runs)
    {m : Mark} (mark : m ∈ source.marks) (sees : visible runs source r m.1 = true)
    (low : target.height < r.height) (covers : target.covers m.1 = true) : m ∈ target.marks := by
  simp only [visible, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at sees
  rcases lt_trichotomy target.height source.height with below | same | above
  · exact match_of_check checked sourceMem targetMem mark below covers
  · have eq : target = source := by
      obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp targetMem
      obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp sourceMem
      have index := (heights_nodup_of_check checked).getElem_inj_iff
        (hi := by simpa using hi) (hj := by simpa using hj)
      have equal := index.mp (by simpa using same)
      cases equal
      rfl
    rwa [eq]
  · have hit : (runs.any fun s => source.height < s.height && s.height < r.height && s.covers m.1) = true :=
      List.any_eq_true.mpr ⟨target,targetMem,by simp [above,low,covers]⟩
    exact (Bool.false_ne_true (sees.2.symm.trans hit)).elim

/-- Promotion preserves the balance of a covered segment above the
insertion run when the newly visible markers in it have net turn zero. -/
def PromotionBalanceAbove (runs : List Run) (r : Run) (added : List Mark) : Prop :=
  ∀ s ∈ runs, s ≠ r → ∀ a b, (a,b) ∈ s.segments →
    constrained runs s a b = true →
    balanceWhere (fun m => a < m.1 && m.1 < b && visible runs r s m.1) added = 0

/-- Marking visible rays preserves the checker exactly when the new
segments and the old covered segments receiving those rays balance. -/
theorem check_insert_visible_marks_iff {past future : List Run} {r : Run}
    (checked : check (past ++ r :: future) = true)
    (pre added post : List Mark) (read : r.marks = pre ++ post)
    (ordered : ({r with marks := pre ++ added ++ post} : Run).wellOrdered = true)
    (visibleMarks : ∀ m ∈ added, ∃ source ∈ past ++ r :: future,
      m ∈ source.marks ∧ visible (past ++ r :: future) source r m.1 = true) :
    check (past ++ {r with marks := pre ++ added ++ post} :: future) = true ↔
    (let extended := {r with marks := pre ++ added ++ post}
     ∀ a b, (a,b) ∈ extended.segments → constrained (past ++ r :: future) r a b = true →
       visibleBalance (past ++ r :: future) r a b = 0) ∧
    PromotionBalanceAbove (past ++ r :: future) r added := by
  let runs := past ++ r :: future
  let extended := {r with marks := pre ++ added ++ post}
  let update (s : Run) := if s = r then extended else s
  have updateR : update r = extended := ite_eq_left rfl
  have height (s : Run) : (update s).height = s.height := by
    by_cases eq : s = r
    · subst s
      rw [updateR]
    · simp [update,eq]
  have start (s : Run) : (update s).start = s.start := by
    by_cases eq : s = r
    · subst s
      rw [updateR]
    · simp [update,eq]
  have finish (s : Run) : (update s).finish = s.finish := by
    by_cases eq : s = r
    · subst s
      rw [updateR]
    · simp [update,eq]
  have heading (s : Run) : (update s).forward = s.forward := by
    simp only [Run.forward,start,finish]
  have left (s : Run) : (update s).left = s.left := by
    simp only [Run.left,start,finish]
  have right (s : Run) : (update s).right = s.right := by
    simp only [Run.right,start,finish]
  have cover (s : Run) (x : Nat) : (update s).covers x = s.covers x := by
    simp only [Run.covers,left,right]
  have kept {s : Run} {m : Mark} : m ∈ s.marks → m ∈ (update s).marks := by
    by_cases eq : s = r
    · subst s
      rw [updateR,read]
      simp only [extended,List.mem_append]
      tauto
    · simp only [update,eq,ite_false,imp_self]
  have updatedMark {s : Run} {m : Mark} :
      m ∈ (update s).marks → m ∈ s.marks ∨ s = r ∧ m ∈ added := by
    by_cases eq : s = r
    · subst s
      rw [updateR,read]
      simp only [extended,List.mem_append,true_and]
      tauto
    · simp only [update,eq,ite_false,false_and,or_false,imp_self]
  have fixed (s : Run) (mem : s ∈ past ++ future) : update s = s := by
    apply ite_eq_right
    have distinct := (heights_nodup_of_check checked)
    rw [List.map_append,List.map_cons,List.nodup_append] at distinct
    intro eq
    subst s
    rcases List.mem_append.mp mem with early | late
    · exact distinct.2.2 _ (List.mem_map_of_mem early) _ List.mem_cons_self rfl
    · exact (List.nodup_cons.mp distinct.2.1).1 (List.mem_map_of_mem late)
  have rewritten : runs.map update = past ++ extended :: future := by
    simp only [runs,List.map_append,List.map_cons,updateR]
    rw [List.map_congr_left (g := id) (fun s mem => fixed s (List.mem_append_left _ mem)),
      List.map_congr_left (g := id) (fun s mem => fixed s (List.mem_append_right _ mem))]
    simp
  rw [← rewritten]
  have stations : stationAbscissas (runs.map update) = stationAbscissas runs := by
    simp [stationAbscissas,List.head?_map,Option.map_map,Function.comp_def,start,finish]
  have oldConnections := RunConnections.of_check checked
  have joined (s t : Run) : joins (runs.map update) (update s) (update t) = joins runs s t := by
    simp only [joins,List.all_map,Function.comp_def,start,finish,heading,height,cover]
  have newConnections : RunConnections (runs.map update) := by
    refine ⟨stations ▸ oldConnections.stations,?_,?_⟩
    · intro s t adjacent
      rw [← List.map_tail,List.zip_map] at adjacent
      obtain ⟨⟨a,b⟩,mem,eq⟩ := List.mem_map.mp adjacent
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      rw [joined]
      exact oldConnections.connectors a b mem
    · intro s mem m has
      obtain ⟨old,hm,rfl⟩ := List.mem_map.mp mem
      rw [stations]
      rcases updatedMark has with oldMark | ⟨_,newMark⟩
      · exact oldConnections.marks old hm m oldMark
      · obtain ⟨source,hs,mark,_⟩ := visibleMarks m newMark
        exact oldConnections.marks source hs m mark
  have newHeading : ((runs.map update).head?.map Run.forward).getD false = true := by
    have simple := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp checked).1).1
    simp only [simpleCenterline,Bool.and_eq_true] at simple
    simpa only [List.head?_map,Option.map_map,Function.comp_def,heading] using simple.1.1.1.1.1.2
  have matched : matchingRays (runs.map update) = true := by
    simp only [matchingRays,List.all_map,Function.comp_def,List.all_eq_true,height,cover]
    intro s sm m hm t tm
    split
    · rename_i reach
      have ⟨low,covers⟩ : t.height < s.height ∧ t.covers m.1 = true := by
        simpa only [Bool.and_eq_true,decide_eq_true_eq] using reach
      apply List.contains_iff_mem.mpr
      apply kept
      rcases updatedMark hm with oldMark | ⟨rfl,newMark⟩
      · exact match_of_check checked sm tm oldMark low covers
      · obtain ⟨source,hs,mark,sees⟩ := visibleMarks m newMark
        exact matches_of_visible_lower_mark checked hs tm mark sees low covers
    · rfl
  have constrained' (s : Run) (a b : Nat) :
      constrained (runs.map update) (update s) a b = constrained runs s a b := by
    apply Bool.eq_iff_iff.mpr
    simp only [constrained_iff,List.mem_map]
    constructor
    · intro h x lo hi
      obtain ⟨_,⟨t,ht,rfl⟩,low,leftAt,rightAt⟩ := h x lo hi
      exact ⟨t,ht,by simpa only [height] using low,
        by simpa only [left] using leftAt,by simpa only [right] using rightAt⟩
    · intro h x lo hi
      obtain ⟨t,ht,low,leftAt,rightAt⟩ := h x lo hi
      exact ⟨update t,⟨t,ht,rfl⟩,by simpa only [height] using low,
        by simpa only [left] using leftAt,by simpa only [right] using rightAt⟩
  have visible' (s t : Run) (x : Nat) :
      visible (runs.map update) (update s) (update t) x = visible runs s t x := by
    simp only [visible,List.any_map,Function.comp_def,height,cover]
  have balances (s : Run) (a b : Nat) :
      visibleBalance (runs.map update) (update s) a b = visibleBalance runs s a b +
        balanceWhere (fun m => a < m.1 && m.1 < b && visible runs r s m.1) added := by
    let weight (t : Run) (marks : List Mark) :=
      balanceWhere (fun m => a < m.1 && m.1 < b && visible runs t s m.1) marks
    simp only [visibleBalance,List.map_map,Function.comp_def,visible']
    change (runs.map fun t => weight t (update t).marks).sum =
      (runs.map fun t => weight t t.marks).sum + weight r added
    have previous : (past.map fun t => weight t (update t).marks) =
        past.map (fun t => weight t t.marks) := by
      apply List.map_congr_left
      intro t mem
      rw [fixed t (List.mem_append_left _ mem)]
    have later : (future.map fun t => weight t (update t).marks) =
        future.map (fun t => weight t t.marks) := by
      apply List.map_congr_left
      intro t mem
      rw [fixed t (List.mem_append_right _ mem)]
    simp only [runs,List.map_append,List.map_cons,updateR,List.sum_append,List.sum_cons,previous,later]
    have marked : weight r extended.marks = weight r r.marks + weight r added := by
      simp only [extended,weight,read,balanceWhere,List.filter_append,List.map_append,balance_append]
      omega
    rw [marked]
    omega
  have unchangedSelf (a b : Nat) :
      visibleBalance (runs.map update) (update r) a b = visibleBalance runs r a b := by
    rw [balances]
    simp [balanceWhere,visible,balance]
  constructor
  · intro valid
    have included {s : Run} (member : s ∈ runs) : update s ∈ runs.map update :=
      List.mem_map_of_mem member
    have rMember : r ∈ runs := List.mem_append_right _ List.mem_cons_self
    refine ⟨?_,?_⟩
    · dsimp only
      intro a b seg covered
      have segment : (a,b) ∈ (update r).segments := by rwa [updateR]
      have coverage : constrained (runs.map update) (update r) a b = true := by rwa [constrained']
      simpa only [unchangedSelf] using balance_of_check valid (included rMember) segment coverage
    · intro s member different a b seg coverOld
      have segNew : (a,b) ∈ (update s).segments := by simpa only [update,different,ite_false] using seg
      have coverage : constrained (runs.map update) (update s) a b = true := by rwa [constrained']
      have before := balance_of_check checked member seg coverOld
      have after := balance_of_check valid (included member) segNew coverage
      rw [balances,before,Int.zero_add] at after
      exact after
  · intro ⟨splitBalance,upperBalance⟩
    have balanced : balancedSegments (runs.map update) = true := by
      simp only [balancedSegments,List.all_map,Function.comp_def,List.all_eq_true]
      intro s sm
      rintro ⟨a,b⟩ segment
      change (!constrained (runs.map update) (update s) a b ||
        visibleBalance (runs.map update) (update s) a b == 0) = true
      rw [constrained']
      by_cases covered : constrained runs s a b = true
      · by_cases eq : s = r
        · subst s
          rw [unchangedSelf]
          have zero : visibleBalance runs r a b = 0 :=
            splitBalance a b (by simpa only [updateR] using segment) covered
          simp [covered,zero]
        · have oldSegment : (a,b) ∈ s.segments := by simpa only [update,eq,ite_false] using segment
          rw [balances,upperBalance s sm eq a b oldSegment covered,Int.add_zero]
          have zero : visibleBalance runs s a b = 0 := balance_of_check checked sm oldSegment covered
          simp [covered,zero]
      · simp [Bool.eq_false_iff.mpr covered]
    refine newConnections.check ⟨?_,?_,matched,balanced⟩ newHeading
    · simp only [List.all_map,Function.comp_def,List.all_eq_true]
      intro s sm
      by_cases eq : s = r
      · subst s
        exact updateR ▸ ordered
      · simpa only [update,eq,ite_false] using List.all_eq_true.mp (ordered_of_check checked) s sm
    · simpa only [List.map_map,Function.comp_def,height] using heights_nodup_of_check checked

/-- Mark an existing sequence of visible rays on a run. Its subdivided
segments must balance, and the added rays must have zero net visible
balance in each covered gap above the run. -/
theorem check_insert_visible_marks {past future : List Run} {r : Run}
    (checked : check (past ++ r :: future) = true)
    (pre added post : List Mark) (read : r.marks = pre ++ post)
    (ordered : ({r with marks := pre ++ added ++ post} : Run).wellOrdered = true)
    (visibleMarks : ∀ m ∈ added, ∃ source ∈ past ++ r :: future,
      m ∈ source.marks ∧ visible (past ++ r :: future) source r m.1 = true)
    (splitBalance : let extended := {r with marks := pre ++ added ++ post}
      ∀ a b, (a,b) ∈ extended.segments → constrained (past ++ r :: future) r a b = true →
        visibleBalance (past ++ r :: future) r a b = 0)
    (upperBalance : ∀ s ∈ past ++ r :: future, s ≠ r → ∀ a b, (a,b) ∈ s.segments →
      constrained (past ++ r :: future) s a b = true →
      balanceWhere (fun m => a < m.1 && m.1 < b && visible (past ++ r :: future) r s m.1) added = 0) :
    check (past ++ {r with marks := pre ++ added ++ post} :: future) = true := by
  classical
  exact (check_insert_visible_marks_iff checked pre added post read ordered visibleMarks).mpr
    ⟨splitBalance,upperBalance⟩

/-- Adjacent entries of a strictly increasing coordinate list. -/
theorem adjacent_coordinates_zip_tail {xs : List Nat} (sorted : xs.Pairwise (· < ·))
    {a b : Nat} (aMem : a ∈ xs) (bMem : b ∈ xs) (ab : a < b)
    (clear : ∀ p ∈ xs, ¬ (a < p ∧ p < b)) : (a,b) ∈ xs.zip xs.tail := by
  obtain ⟨i,hi,atA⟩ := List.mem_iff_getElem.mp aMem
  obtain ⟨j,hj,atB⟩ := List.mem_iff_getElem.mp bMem
  have order : i < j := by
    rcases lt_trichotomy i j with lt | rfl | gt
    · exact lt
    · exact (ab.ne (atA.symm.trans atB)).elim
    · have earlier := List.pairwise_iff_getElem.mp sorted j i hj hi gt
      rw [atB,atA] at earlier
      omega
  have next : i+1 = j := by
    by_contra ne
    have mid : i+1 < j := by omega
    have fits : i+1 < xs.length := mid.trans hj
    have afterA := List.pairwise_iff_getElem.mp sorted i (i+1) hi fits (Nat.lt_succ_self _)
    have beforeB := List.pairwise_iff_getElem.mp sorted (i+1) j fits hj mid
    rw [atA] at afterA
    rw [atB] at beforeB
    exact clear xs[i+1] (List.getElem_mem fits) ⟨afterA,beforeB⟩
  apply List.mem_iff_getElem.mpr
  have iFits : i < xs.length := hi
  have jFits : j < xs.length := hj
  refine ⟨i,by rw [List.length_zip,List.length_tail]; omega,?_⟩
  simp only [List.getElem_zip,List.getElem_tail,next]
  exact Prod.ext atA atB

private theorem Run.segment_of_adjacent_points
    {r : Run} (ordered : r.wellOrdered = true) {a b : Nat}
    (aMem : a ∈ r.points) (bMem : b ∈ r.points) (ab : a < b)
    (clear : ∀ p ∈ r.points, ¬ (a < p ∧ p < b)) : (a,b) ∈ r.segments :=
  adjacent_coordinates_zip_tail (r.pointsLeftToRight_increasing ordered)
    (Run.mem_pointsLeftToRight.mpr aMem) (Run.mem_pointsLeftToRight.mpr bMem) ab
    (fun p hp => clear p (Run.mem_pointsLeftToRight.mp hp))

/-- A split of the marker list identifies an old segment. Inserting
strictly ordered coordinates in its interior preserves traversal order. -/
theorem Run.insert_betweenMarks_order {r : Run} (pre added post : List Mark)
    (read : r.marks = pre ++ post) (ordered : r.wellOrdered = true)
    (inGap : ∀ m ∈ added, (r.gapBetweenMarks pre post).1 < m.1 ∧ m.1 < (r.gapBetweenMarks pre post).2)
    (sorted : added.Pairwise (fun a b => if r.forward then a.1 < b.1 else b.1 < a.1)) :
    r.gapBetweenMarks pre post ∈ r.segments ∧
      ({r with marks := pre ++ added ++ post} : Run).wellOrdered = true := by
  let leading := r.start :: pre.map Prod.fst
  let trailing := post.map Prod.fst ++ [r.finish]
  let a := leading.getLast (by simp [leading])
  let b := trailing.head (by simp [trailing])
  let travel (x y : Nat) : Prop := if r.forward then x < y else y < x
  have points : r.points = leading ++ trailing := by
    simp [Run.points,leading,trailing,read,List.append_assoc]
  have old : r.points.Pairwise travel := by
    have orderedPoints := r.pointsLeftToRight_increasing ordered
    cases dir : r.forward <;>
      simpa only [travel,Run.pointsLeftToRight,dir,ite_true,ite_false,Bool.false_eq_true,List.pairwise_reverse]
        using orderedPoints
  obtain ⟨lead,tail,across⟩ := List.pairwise_append.mp (points ▸ old)
  have atLast : leading = leading.dropLast ++ [a] := (List.dropLast_append_getLast (by simp [leading])).symm
  have atFirst : trailing = b :: trailing.tail := (List.cons_head_tail (by simp [trailing])).symm
  have aIn : a ∈ leading := by rw [atLast]; simp
  have bIn : b ∈ trailing := by rw [atFirst]; simp
  have direction := across a aIn b bIn
  have leadBound (p : Nat) (mem : p ∈ leading) : if r.forward then p ≤ a else a ≤ p := by
    rw [atLast] at mem
    rcases List.mem_append.mp mem with early | last
    · have rel := (List.pairwise_append.mp (atLast ▸ lead)).2.2 p early a (by simp)
      cases dir : r.forward <;> simp only [travel,dir,ite_true,ite_false,Bool.false_eq_true] at rel ⊢ <;>
        exact rel.le
    · rw [List.mem_singleton.mp last]
      split <;> exact le_rfl
  have tailBound (p : Nat) (mem : p ∈ trailing) : if r.forward then b ≤ p else p ≤ b := by
    rw [atFirst] at mem
    rcases List.mem_cons.mp mem with rfl | later
    · split <;> exact le_rfl
    · have rel := (List.pairwise_cons.mp (atFirst ▸ tail)).1 p later
      cases dir : r.forward <;> simp only [travel,dir,ite_true,ite_false,Bool.false_eq_true] at rel ⊢ <;>
        exact rel.le
  have gap : (min a b,max a b) ∈ r.segments := by
    have aPoint : a ∈ r.points := points.symm ▸ List.mem_append_left _ aIn
    have bPoint : b ∈ r.points := points.symm ▸ List.mem_append_right _ bIn
    have pointOutside (p : Nat) (mem : p ∈ r.points) : ¬ (min a b < p ∧ p < max a b) := by
      rw [points] at mem
      rcases List.mem_append.mp mem with left | right
      · have bound := leadBound p left
        cases dir : r.forward <;> simp only [travel,dir,ite_true,ite_false,Bool.false_eq_true] at direction bound <;> omega
      · have bound := tailBound p right
        cases dir : r.forward <;> simp only [travel,dir,ite_true,ite_false,Bool.false_eq_true] at direction bound <;> omega
    cases dir : r.forward
    · have ba : b < a := by simpa only [travel,dir,ite_false,Bool.false_eq_true] using direction
      rw [min_eq_right ba.le,max_eq_left ba.le] at pointOutside ⊢
      exact r.segment_of_adjacent_points ordered bPoint aPoint ba pointOutside
    · have ab : a < b := by simpa only [travel,dir,ite_true] using direction
      rw [min_eq_left ab.le,max_eq_right ab.le] at pointOutside ⊢
      exact r.segment_of_adjacent_points ordered aPoint bPoint ab pointOutside
  refine ⟨gap,?_⟩
  let extended := {r with marks := pre ++ added ++ post}
  have extendedPoints : extended.points = leading ++ added.map Prod.fst ++ trailing := by
    simp [extended,Run.points,leading,trailing,List.map_append,List.append_assoc]
  have before (x : Nat) (inLead : x ∈ leading) (y : Nat) (inBlock : y ∈ added.map Prod.fst) :
      travel x y := by
    obtain ⟨m,mem,rfl⟩ := List.mem_map.mp inBlock
    have inside : min a b < m.1 ∧ m.1 < max a b := inGap m mem
    have bound := leadBound x inLead
    cases dir : r.forward <;> simp only [travel,dir,ite_true,ite_false,Bool.false_eq_true] at direction bound ⊢ <;> omega
  have after (x : Nat) (inBlock : x ∈ added.map Prod.fst) (y : Nat) (inTail : y ∈ trailing) :
      travel x y := by
    obtain ⟨m,mem,rfl⟩ := List.mem_map.mp inBlock
    have inside : min a b < m.1 ∧ m.1 < max a b := inGap m mem
    have bound := tailBound y inTail
    cases dir : r.forward <;> simp only [travel,dir,ite_true,ite_false,Bool.false_eq_true] at direction bound ⊢ <;> omega
  have total : extended.points.Pairwise travel := by
    rw [extendedPoints,List.pairwise_append,List.pairwise_append]
    exact ⟨⟨lead,List.pairwise_map.mpr sorted,before⟩,tail,fun x xm y ym =>
      (List.mem_append.mp xm).elim (fun inLead => across x inLead y ym) (fun inBlock => after x inBlock y ym)⟩
  apply List.all_eq_true.mpr
  intro p segment
  have comparison := rel_of_adjacent total segment
  change (if r.forward = true then decide (p.1 < p.2) else decide (p.2 < p.1)) = true
  cases dir : r.forward <;> simpa only [travel,dir,ite_true,ite_false,Bool.false_eq_true,decide_eq_true_eq]
    using comparison

private theorem Run.segments_of_insert_in_gap {r : Run} (pre added post : List Mark)
    (read : r.marks = pre ++ post) (ordered : r.wellOrdered = true)
    {lo hi : Nat} (oldGap : (lo,hi) ∈ r.segments)
    (inside : ∀ m ∈ added, lo < m.1 ∧ m.1 < hi)
    (newOrdered : ({r with marks := pre ++ added ++ post} : Run).wellOrdered = true)
    {a b : Nat} (newGap : (a,b) ∈ ({r with marks := pre ++ added ++ post} : Run).segments) :
    (a,b) ∈ r.segments ∨ lo ≤ a ∧ b ≤ hi := by
  let extended := {r with marks := pre ++ added ++ post}
  have keeps : ∀ p ∈ r.points, p ∈ extended.points := by
    intro p mem
    simp only [Run.points,read,extended,List.mem_cons,List.mem_append,List.map_append] at mem ⊢
    tauto
  have points : ∀ p ∈ extended.points, p ∈ r.points ∨ lo < p ∧ p < hi := by
    intro p mem
    simp only [Run.points,read,extended,List.mem_cons,List.mem_append,List.map_append] at mem ⊢
    by_cases inAdded : p ∈ added.map Prod.fst
    · obtain ⟨m,hm,rfl⟩ := List.mem_map.mp inAdded
      exact Or.inr (inside m hm)
    · tauto
  have ⟨atA,atB⟩ := Run.segment_endpoints_mem newGap
  have width := Run.segment_lt newOrdered newGap
  have endpoints := Run.segment_endpoints_mem oldGap
  have loOutside := extended.no_point_inside_segment newOrdered newGap (keeps lo endpoints.1)
  have hiOutside := extended.no_point_inside_segment newOrdered newGap (keeps hi endpoints.2)
  rcases points a atA with oldA | newA <;> rcases points b atB with oldB | newB
  · exact Or.inl (r.segment_of_adjacent_points ordered oldA oldB width
      (fun p mem => extended.no_point_inside_segment newOrdered newGap (keeps p mem)))
  all_goals exact Or.inr (by omega)

private theorem Run.covers_at_segment {r : Run} (ordered : r.wellOrdered = true)
    {lo hi x : Nat} (seg : (lo,hi) ∈ r.segments) (left : lo ≤ x) (right : x ≤ hi) :
    r.covers x = true := by
  obtain ⟨atLo,atHi⟩ := Run.segment_endpoints_mem seg
  have a := r.point_between_edges ordered atLo
  have b := r.point_between_edges ordered atHi
  simp only [Run.covers,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨a.1.trans left,right.trans b.2⟩

/-- Once the chosen markers balance the subdivided gap, preservation
of the checker is equivalent to balancing their contributions above it. -/
theorem check_promote_visible_marks_in_gap_iff_balance_above {past future : List Run} {r : Run}
    (checked : check (past ++ r :: future) = true)
    (pre added post : List Mark) (read : r.marks = pre ++ post)
    (newOrdered : ({r with marks := pre ++ added ++ post} : Run).wellOrdered = true)
    {lo hi : Nat} (gap : (lo,hi) ∈ r.segments)
    (addedInGap : ∀ m ∈ added, lo < m.1 ∧ m.1 < hi)
    (visibleSource : ∀ m ∈ added,
      ∃ s ∈ past ++ r :: future, m ∈ s.marks ∧ lo < m.1 ∧ m.1 < hi ∧
        visible (past ++ r :: future) s r m.1 = true)
    (split : let extended := {r with marks := pre ++ added ++ post}
      ∀ a b, (a,b) ∈ extended.segments → lo ≤ a → b ≤ hi →
        constrained (past ++ r :: future) r a b = true → visibleBalance (past ++ r :: future) r a b = 0) :
    check (past ++ {r with marks := pre ++ added ++ post} :: future) = true ↔
      PromotionBalanceAbove (past ++ r :: future) r added := by
  let runs := past ++ r :: future
  have rMem : r ∈ runs := List.mem_append_right _ List.mem_cons_self
  have oldOrdered := List.all_eq_true.mp (ordered_of_check checked) r rMem
  have visibleMark (m : Mark) (mem : m ∈ added) :
      ∃ s ∈ runs, m ∈ s.marks ∧ visible runs s r m.1 = true := by
    obtain ⟨s,sm,mark,_,_,sees⟩ := visibleSource m mem
    exact ⟨s,sm,mark,sees⟩
  rw [check_insert_visible_marks_iff checked pre added post read newOrdered visibleMark]
  refine ⟨And.right,fun above => ⟨?_,above⟩⟩
  dsimp only
  intro a b segment covered
  rcases r.segments_of_insert_in_gap pre added post read oldOrdered gap addedInGap newOrdered segment with
    old | ⟨left,right⟩
  · exact balance_of_check checked rMem old covered
  · exact split a b segment left right covered

/-- A matched insertion must balance the new subsegments and the
covered segments that receive the promoted rays. -/
theorem check_promote_visible_marks_in_gap_of_balance_above {past future : List Run} {r : Run}
    (checked : check (past ++ r :: future) = true)
    (pre added post : List Mark) (read : r.marks = pre ++ post)
    (newOrdered : ({r with marks := pre ++ added ++ post} : Run).wellOrdered = true)
    {lo hi : Nat} (gap : (lo,hi) ∈ r.segments)
    (addedInGap : ∀ m ∈ added, lo < m.1 ∧ m.1 < hi)
    (visibleSource : ∀ m ∈ added,
      ∃ s ∈ past ++ r :: future, m ∈ s.marks ∧ lo < m.1 ∧ m.1 < hi ∧
        visible (past ++ r :: future) s r m.1 = true)
    (split : let extended := {r with marks := pre ++ added ++ post}
      ∀ a b, (a,b) ∈ extended.segments → lo ≤ a → b ≤ hi →
        constrained (past ++ r :: future) r a b = true → visibleBalance (past ++ r :: future) r a b = 0)
    (balanceAbove : PromotionBalanceAbove (past ++ r :: future) r added) :
    check (past ++ {r with marks := pre ++ added ++ post} :: future) = true := by
  exact (check_promote_visible_marks_in_gap_iff_balance_above checked pre added post read newOrdered gap
    addedInGap visibleSource split).mpr balanceAbove

/-- A coordinate in the closed interval spanned by the chosen markers. -/
def MarkerSupportSpans (added : List Mark) (x : Nat) : Prop :=
  ∃ m ∈ added, ∃ n ∈ added, m.1 ≤ x ∧ x ≤ n.1

theorem MarkerSupportSpans.inside_gap {added : List Mark} {x lo hi : Nat}
    (spans : MarkerSupportSpans added x) (inGap : ∀ m ∈ added, lo < m.1 ∧ m.1 < hi) :
    lo < x ∧ x < hi := by
  obtain ⟨m,hm,n,hn,left,right⟩ := spans
  exact ⟨(inGap m hm).1.trans_le left,right.trans_lt (inGap n hn).2⟩

/-- Higher endpoints only matter if they lie between chosen markers. -/
theorem promotion_balance_above_of_clear_support {runs : List Run} {r : Run} {added : List Mark}
    (checked : check runs = true) (rMem : r ∈ runs)
    {lo hi : Nat} (gap : (lo,hi) ∈ r.segments)
    (addedInGap : ∀ m ∈ added, lo < m.1 ∧ m.1 < hi)
    (balanced : balance (added.map Prod.snd) = 0)
    (upperEnds : ∀ s ∈ runs, r.height < s.height →
      ¬ MarkerSupportSpans added s.start ∧ ¬ MarkerSupportSpans added s.finish) :
    PromotionBalanceAbove runs r added := by
  have oldOrdered := List.all_eq_true.mp (ordered_of_check checked) r rMem
  intro s sm _ a b segment _
  by_cases above : r.height < s.height
  · have outside (x : Nat) (point : x ∈ s.points) : ¬ MarkerSupportSpans added x := by
      intro spans
      have ⟨loX,xHi⟩ := spans.inside_gap addedInGap
      have ends := upperEnds s sm above
      rcases List.mem_append.mp point with initial | final
      · rcases List.mem_cons.mp initial with rfl | mark
        · exact ends.1 spans
        · obtain ⟨m,hm,rfl⟩ := List.mem_map.mp mark
          have onR := match_of_check checked sm rMem hm above
            (r.covers_at_segment oldOrdered gap loX.le xHi.le)
          exact r.no_point_inside_segment oldOrdered gap
            (by simp [Run.points,List.mem_map_of_mem onR]) ⟨loX,xHi⟩
      · have atEnd := List.mem_singleton.mp final
        exact ends.2 (atEnd ▸ spans)
    have ends := Run.segment_endpoints_mem segment
    have relation {m n : Mark} (hm : m ∈ added) (hn : n ∈ added)
        {x : Nat} (clear : ¬ MarkerSupportSpans added x) :
        (x < m.1 ↔ x < n.1) ∧ (m.1 < x ↔ n.1 < x) := by
      have noMN (hx : m.1 ≤ x) (hy : x ≤ n.1) : False := clear ⟨m,hm,n,hn,hx,hy⟩
      have noNM (hx : n.1 ≤ x) (hy : x ≤ m.1) : False := clear ⟨n,hn,m,hm,hx,hy⟩
      exact ⟨⟨fun hx => Nat.lt_of_not_ge (fun hy => noNM hy hx.le),
        fun hy => Nat.lt_of_not_ge (fun hx => noMN hx hy.le)⟩,
        ⟨fun hx => Nat.lt_of_not_ge (fun hy => noMN hx.le hy),
          fun hy => Nat.lt_of_not_ge (fun hx => noNM hy.le hx)⟩⟩
    have sameCover {m n : Mark} (hm : m ∈ added) (hn : n ∈ added)
        (t : Run) (tm : t ∈ runs) (higher : r.height < t.height) : t.covers m.1 = t.covers n.1 := by
      obtain ⟨leftEnd,rightEnd⟩ := upperEnds t tm higher
      have start := relation hm hn leftEnd
      have finish := relation hm hn rightEnd
      apply Bool.eq_iff_iff.mpr
      simp only [Run.covers,Run.left,Run.right,Bool.and_eq_true,Nat.min_def,Nat.max_def]
      split_ifs <;> simp only [decide_eq_true_eq,← not_lt,start,finish]
    have sameVisible {m n : Mark} (hm : m ∈ added) (hn : n ∈ added) :
        visible runs r s m.1 = visible runs r s n.1 := by
      have anySame : (runs.any fun t => r.height < t.height && t.height < s.height && t.covers m.1) =
          (runs.any fun t => r.height < t.height && t.height < s.height && t.covers n.1) := by
        apply Bool.eq_iff_iff.mpr
        simp only [List.any_eq_true,Bool.and_eq_true,decide_eq_true_eq]
        constructor
        · rintro ⟨t,tm,⟨higher,lower⟩,covers⟩
          exact ⟨t,tm,⟨higher,lower⟩,(sameCover hm hn t tm higher).symm.trans covers⟩
        · rintro ⟨t,tm,⟨higher,lower⟩,covers⟩
          exact ⟨t,tm,⟨higher,lower⟩,(sameCover hm hn t tm higher).trans covers⟩
      simp only [visible,sameCover hm hn s sm above,anySame]
    let selected := fun m : Mark => a < m.1 && m.1 < b && visible runs r s m.1
    have sameTest (m n : Mark) (hm : m ∈ added) (hn : n ∈ added) : selected m = selected n := by
      simp only [selected,(relation hm hn (outside a ends.1)).1,
        (relation hm hn (outside b ends.2)).2,sameVisible hm hn]
    change balanceWhere selected added = 0
    by_cases someSelected : ∃ m ∈ added, selected m = true
    · obtain ⟨m,hm,yes⟩ := someSelected
      have allSelected := List.filter_eq_self.mpr fun n hn => (sameTest n m hn hm).trans yes
      simpa only [balanceWhere,allSelected] using balanced
    · have noneSelected := List.filter_eq_nil_iff.mpr fun m hm =>
        fun yes => someSelected ⟨m,hm,yes⟩
      simp only [balanceWhere,noneSelected,List.map_nil,balance]
  · simp [balanceWhere,visible,above,balance]

/-- If no higher endpoint lies in the gap, a balanced block is seen
as a whole by any covered segment that sees one of its markers. -/
theorem promotion_balance_above_of_clear_gap {runs : List Run} {r : Run} {added : List Mark}
    (checked : check runs = true) (rMem : r ∈ runs)
    {lo hi : Nat} (gap : (lo,hi) ∈ r.segments)
    (addedInGap : ∀ m ∈ added, lo < m.1 ∧ m.1 < hi)
    (balanced : balance (added.map Prod.snd) = 0)
    (upperEnds : ∀ s ∈ runs, r.height < s.height →
      ¬ (lo < s.start ∧ s.start < hi) ∧ ¬ (lo < s.finish ∧ s.finish < hi)) :
    PromotionBalanceAbove runs r added :=
  promotion_balance_above_of_clear_support checked rMem gap addedInGap balanced
    (fun s mem above =>
      ⟨fun h => (upperEnds s mem above).1 (h.inside_gap addedInGap),
        fun h => (upperEnds s mem above).2 (h.inside_gap addedInGap)⟩)

/-- Promote chosen visible rays in a single gap. At higher runs,
the inserted rays are seen together or unseen together when no
higher endpoint lies inside the gap. -/
theorem check_promote_visible_marks_in_gap {past future : List Run} {r : Run}
    (checked : check (past ++ r :: future) = true)
    (pre added post : List Mark) (read : r.marks = pre ++ post)
    (newOrdered : ({r with marks := pre ++ added ++ post} : Run).wellOrdered = true)
    {lo hi : Nat} (gap : (lo,hi) ∈ r.segments)
    (addedInGap : ∀ m ∈ added, lo < m.1 ∧ m.1 < hi)
    (visibleSource : ∀ m ∈ added,
      ∃ s ∈ past ++ r :: future, m ∈ s.marks ∧ lo < m.1 ∧ m.1 < hi ∧
        visible (past ++ r :: future) s r m.1 = true)
    (split : let extended := {r with marks := pre ++ added ++ post}
      ∀ a b, (a,b) ∈ extended.segments → lo ≤ a → b ≤ hi →
        constrained (past ++ r :: future) r a b = true → visibleBalance (past ++ r :: future) r a b = 0)
    (balanced : balance (added.map Prod.snd) = 0)
    (upperEnds : ∀ s ∈ past ++ r :: future, r.height < s.height →
      ¬ (lo < s.start ∧ s.start < hi) ∧ ¬ (lo < s.finish ∧ s.finish < hi)) :
    check (past ++ {r with marks := pre ++ added ++ post} :: future) = true := by
  exact check_promote_visible_marks_in_gap_of_balance_above checked pre added post read newOrdered gap
    addedInGap visibleSource split
    (promotion_balance_above_of_clear_gap checked (List.mem_append_right _ List.mem_cons_self)
      gap addedInGap balanced upperEnds)

/-- If one gap is subdivided by all the rays it sees, the new gaps
have no visible rays in their interiors. The insertion preserves the
diagram if the block is balanced and no higher run starts or ends in
the original gap. -/
theorem check_promote_all_visible_marks_in_gap {past future : List Run} {r : Run}
    (checked : check (past ++ r :: future) = true)
    (pre added post : List Mark) (read : r.marks = pre ++ post)
    (newOrdered : ({r with marks := pre ++ added ++ post} : Run).wellOrdered = true)
    {lo hi : Nat} (gap : (lo,hi) ∈ r.segments)
    (addedInGap : ∀ m ∈ added, lo < m.1 ∧ m.1 < hi)
    (allVisible : ∀ m, m ∈ added ↔
      ∃ s ∈ past ++ r :: future, m ∈ s.marks ∧ lo < m.1 ∧ m.1 < hi ∧
        visible (past ++ r :: future) s r m.1 = true)
    (balanced : balance (added.map Prod.snd) = 0)
    (upperEnds : ∀ s ∈ past ++ r :: future, r.height < s.height →
      ¬ (lo < s.start ∧ s.start < hi) ∧ ¬ (lo < s.finish ∧ s.finish < hi)) :
    check (past ++ {r with marks := pre ++ added ++ post} :: future) = true := by
  let runs := past ++ r :: future
  let extended := {r with marks := pre ++ added ++ post}
  refine check_promote_visible_marks_in_gap checked pre added post read newOrdered gap addedInGap
    (fun m mem => (allVisible m).mp mem) ?_ balanced upperEnds
  dsimp only
  intro a b segment left right _
  have none (s : Run) (sm : s ∈ runs) (m : Mark) (mem : m ∈ s.marks)
      (aLt : a < m.1) (bGt : m.1 < b) : visible runs s r m.1 = false := by
    apply Bool.eq_false_iff.mpr
    intro sees
    have chosen := (allVisible m).mpr ⟨s,sm,mem,left.trans_lt aLt,bGt.trans_le right,sees⟩
    have point : m.1 ∈ extended.points := by
      unfold extended Run.points
      apply List.mem_append_left
      apply List.mem_cons_of_mem
      exact List.mem_map_of_mem (List.mem_append_left _ (List.mem_append_right _ chosen))
    exact extended.no_point_inside_segment newOrdered segment point ⟨aLt,bGt⟩
  unfold visibleBalance
  have weights : (runs.map fun s =>
      balanceWhere (fun m => a < m.1 && m.1 < b && visible runs s r m.1) s.marks) =
      runs.map (fun _ => (0 : Int)) := by
    apply List.map_congr_left
    intro s sm
    have empty : s.marks.filter (fun m => a < m.1 && m.1 < b && visible runs s r m.1) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro m hm
      simp only [Bool.and_eq_true,decide_eq_true_eq]
      rintro ⟨⟨lo,hi⟩,sees⟩
      exact Bool.false_ne_true ((none s sm m hm lo hi).symm.trans sees)
    simp only [balanceWhere,empty,List.map_nil,balance]
  change (runs.map _).sum = 0
  rw [weights]
  simp

end MapFolding.RayDiagram
