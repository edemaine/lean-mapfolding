import MapFolding.EndpointReduction
import MapFolding.ValleyAssembly

/-! Construct the ray diagram for a two-turn valley when one outer
ray run matches the middle run with balanced intervening gaps. -/

namespace MapFolding.GluingCandidate

open List

open RayDiagram RayMatching in
def descendingValleyMarks : List Ray → List Mark
  | [] => []
  | ray :: rest => (3 * (rest.length + 1), ray) :: descendingValleyMarks rest

open RayDiagram RayMatching in
theorem descendingValleyMarks_bounds (rays : List Ray) :
    ∀ m ∈ descendingValleyMarks rays, 3 ≤ m.1 ∧ m.1 ≤ 3 * rays.length := by
  induction rays with
  | nil => simp [descendingValleyMarks]
  | cons ray rest ih =>
    intro m hm
    rcases List.mem_cons.mp hm with rfl | earlier
    · simp only [List.length_cons]
      omega
    · have bound := ih m earlier
      simp only [List.length_cons]
      omega

open RayDiagram RayMatching in
theorem descendingValleyMarks_ordered (rays : List Ray) :
    ((descendingValleyMarks rays).map Prod.fst).Pairwise (fun a b => b < a) := by
  induction rays with
  | nil => exact .nil
  | cons ray rest ih =>
    refine List.pairwise_cons.mpr ⟨?_, ih⟩
    intro x mem
    obtain ⟨m, mm, rfl⟩ := List.mem_map.mp mem
    have bound := (descendingValleyMarks_bounds rest m mm).2
    omega

open RayDiagram RayMatching in
def ascendingValleyMarks (start : Nat) : List Ray → List Mark
  | [] => []
  | ray :: rest => (start, ray) :: ascendingValleyMarks (start + 1) rest

open RayDiagram RayMatching in
theorem ascendingValleyMarks_data (start : Nat) (rays : List Ray) :
    (ascendingValleyMarks start rays).map Prod.snd = rays ∧
    (ascendingValleyMarks start rays).Pairwise (fun a b => a.1 < b.1) ∧
    ∀ m ∈ ascendingValleyMarks start rays, start ≤ m.1 ∧ m.1 < start + rays.length := by
  induction rays generalizing start with
  | nil => simp [ascendingValleyMarks]
  | cons ray rest ih =>
    obtain ⟨read, increasing, bounds⟩ := ih (start + 1)
    refine ⟨by simp [ascendingValleyMarks, read],
      List.pairwise_cons.mpr ⟨fun m hm => (bounds m hm).1, increasing⟩, ?_⟩
    intro m mm
    rcases List.mem_cons.mp mm with rfl | later
    · simp
    · have data := bounds m later
      exact ⟨by omega, by simp only [List.length_cons]; omega⟩

open RayDiagram RayMatching in
theorem wellOrdered_of_pairwise_points {r : Run}
    (ordered : r.points.Pairwise (fun a b => if r.forward then a < b else b < a)) :
    r.wellOrdered = true := by
  generalize eq : r.points = xs at ordered
  unfold Run.wellOrdered
  rw [eq]
  clear eq
  induction xs with
  | nil => rfl
  | cons a tail ih =>
    cases tail with
    | nil => rfl
    | cons b tail =>
      obtain ⟨first, later⟩ := List.pairwise_cons.mp ordered
      have near := first b List.mem_cons_self
      have tailOrdered := ih later
      cases h : r.forward <;>
        simp only [h, Bool.false_eq_true, ↓reduceIte] at near tailOrdered ⊢ <;>
        simpa only [List.tail_cons, List.zip_cons_cons, List.all_cons, near, decide_true, Bool.true_and]
          using tailOrdered

theorem zip_adjacent_snoc {α : Type} (xs : List α) (endAt : α) (ne : xs ≠ []) :
    (xs ++ [endAt]).zip (xs ++ [endAt]).tail =
      xs.zip xs.tail ++ [(xs.getLast ne,endAt)] := by
  induction xs with
  | nil => contradiction
  | cons a xs ih =>
    cases xs with
    | nil => rfl
    | cons b xs =>
      simpa only [List.cons_append, List.tail_cons, List.zip_cons_cons, List.getLast_cons_cons,
        List.cons.injEq, true_and] using ih (List.cons_ne_nil _ _)

open RayDiagram RayMatching in
private theorem wordCheck_of_positioned_valley (p : Mark) (rest bottom : List Mark) (y : Nat)
    (suffix : List Ray)
    (sub : (p :: rest).Sublist bottom)
    (sorted : bottom.Pairwise (fun a b => a.1 < b.1))
    (bounds : ∀ m ∈ bottom, 3 ≤ m.1 ∧ m.1 < y ∧ m.1 % 3 = 0)
    (tailZero : trailing (p :: rest) bottom = 0)
    (internal : ∀ pair ∈ (p :: rest).zip rest, gapBalance pair.1.1 pair.2.1 bottom = 0) :
    let a : Run := ⟨p.1-1, y, 1, p :: rest⟩
    let b : Run := ⟨y, 0, 0, bottom.reverse⟩
    let c : Run := ⟨0, y + 2 + suffix.length, 2, ascendingValleyMarks (y + 2) suffix⟩
    check [a,b,c] = true := by
  let a : Run := ⟨p.1-1, y, 1, p :: rest⟩
  let b : Run := ⟨y, 0, 0, bottom.reverse⟩
  let c : Run := ⟨0, y + 2 + suffix.length, 2, ascendingValleyMarks (y + 2) suffix⟩
  let runs := [a,b,c]
  change check runs = true
  have boundsP := bounds p (sub.subset List.mem_cons_self)
  have topOrder := sorted.sublist sub
  have aDir : a.forward = true := by simp [a, Run.forward]; omega
  have bDir : b.forward = false := by simp [b, Run.forward]
  have cDir : c.forward = true := by simp [c, Run.forward]
  obtain ⟨_, suffixOrder, suffixBounds⟩ := ascendingValleyMarks_data (y + 2) suffix
  have beyond (m : Mark) (mem : m ∈ p :: rest) : p.1-1 < m.1 := by
    rcases List.mem_cons.mp mem with rfl | later
    · omega
    · have lt := (List.pairwise_cons.mp topOrder).1 m later
      omega
  have pointsOrdered {f : Nat → Nat → Prop} {start finish : Nat} {ms : List Mark}
      (inside : ∀ m ∈ ms, f start m.1 ∧ f m.1 finish)
      (msOrder : ms.Pairwise fun a b => f a.1 b.1) (span : f start finish) :
      (start :: ms.map Prod.fst ++ [finish]).Pairwise f := by
    apply List.pairwise_cons.mpr
    constructor
    · intro q mem
      rcases List.mem_append.mp mem with middle | last
      · obtain ⟨m, mm, rfl⟩ := List.mem_map.mp middle
        exact (inside m mm).1
      · exact (List.mem_singleton.mp last).symm ▸ span
    · refine List.pairwise_append.mpr ⟨List.pairwise_map.mpr msOrder, by simp, ?_⟩
      intro x mem y last
      obtain ⟨m, mm, rfl⟩ := List.mem_map.mp mem
      obtain rfl := List.mem_singleton.mp last
      exact (inside m mm).2
  have aOrdered : a.wellOrdered = true := by
    apply wellOrdered_of_pairwise_points
    simpa only [aDir, ↓reduceIte, Run.points, a] using pointsOrdered
      (f := (· < ·)) (start := p.1-1) (finish := y) (ms := p :: rest)
      (fun m mem => ⟨beyond m mem, (bounds m (sub.subset mem)).2.1⟩) topOrder (by omega)
  have bOrdered : b.wellOrdered = true := by
    apply wellOrdered_of_pairwise_points
    simpa only [bDir, Bool.false_eq_true, ↓reduceIte, Run.points, b] using pointsOrdered
      (f := fun a b => b < a) (start := y) (finish := 0) (ms := bottom.reverse)
      (fun m mem => have h := bounds m (List.mem_reverse.mp mem); ⟨h.2.1, by omega⟩)
      (List.pairwise_reverse.mpr sorted) (by omega)
  have cOrdered : c.wellOrdered = true := by
    apply wellOrdered_of_pairwise_points
    simpa only [cDir, ↓reduceIte, Run.points, c] using pointsOrdered
      (f := (· < ·)) (start := 0) (finish := y + 2 + suffix.length)
      (ms := ascendingValleyMarks (y + 2) suffix)
      (fun m mem => ⟨Nat.zero_lt_of_lt ((by omega : 0 < y + 2).trans_le (suffixBounds m mem).1),
        (suffixBounds m mem).2⟩) suffixOrder (by omega)
  let top := p :: rest
  let last := top.getLast (List.cons_ne_nil _ _)
  have segments : a.segments = (p.1-1,p.1) ::
      ((top.zip top.tail).map (fun (m,n) => (m.1,n.1))) ++ [(last.1,y)] := by
    simp only [Run.segments, aDir, ↓reduceIte, Run.points, a]
    change (p.1-1,p.1) :: ((top.map Prod.fst ++ [y]).zip (top.map Prod.fst ++ [y]).tail) = _
    rw [zip_adjacent_snoc _ _ (by simp [top]), List.getLast_map]
    rw [← List.map_tail, List.zip_map]
    rfl
  have aVisible {lo hi : Nat} (loB : p.1-1 ≤ lo) (hiB : hi ≤ y) :
      visibleBalance [b] a lo hi = gapBalance lo hi bottom := by
    unfold visibleBalance gapBalance balanceWhere
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Int.add_zero]
    have filters : b.marks.filter (fun m => lo < m.1 && m.1 < hi && visible [b] b a m.1) =
        (bottom.filter (fun m => lo < m.1 && m.1 < hi)).reverse := by
      change bottom.reverse.filter _ = _
      rw [List.filter_reverse]
      congr 1
      apply List.filter_congr
      intro m _
      by_cases low : lo < m.1 <;> by_cases high : m.1 < hi
      · have atLeft : p.1-1 ≤ m.1 := by omega
        have atRight : m.1 ≤ y := by omega
        simp [low, high, visible, a, b, Run.covers, Run.left, Run.right, atLeft, atRight,
          Nat.min_eq_left (show p.1-1 ≤ y by omega), Nat.max_eq_right (show p.1-1 ≤ y by omega)]
      all_goals simp [low, high]
    rw [filters, List.map_reverse, balance_reverse]
  have aBalance {lo hi : Nat} (seg : (lo,hi) ∈ a.segments) : visibleBalance [b] a lo hi = 0 := by
    rw [segments] at seg
    rcases List.mem_cons.mp seg with init | later
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj init
      rw [aVisible le_rfl boundsP.2.1.le]
      unfold gapBalance balanceWhere
      have empty : (bottom.filter (fun m => p.1-1 < m.1 && m.1 < p.1)) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro m _
        by_cases h : m.1 < p.1
        · simp [h, show ¬ p.1-1 < m.1 by omega]
        · simp [h]
      rw [empty]
      rfl
    · rcases List.mem_append.mp later with pair | final
      · obtain ⟨⟨m,n⟩, inZip, same⟩ := List.mem_map.mp pair
        change (m.1,n.1) = (lo,hi) at same
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj same
        obtain ⟨hasM, hasN⟩ := List.of_mem_zip inZip
        have tailMem : n ∈ top := List.mem_of_mem_tail hasN
        exact (aVisible (beyond m hasM).le (bounds n (sub.subset tailMem)).2.1.le).trans
          (internal (m,n) inZip)
      · obtain ⟨rfl, finishEq⟩ := Prod.mk.inj (List.mem_singleton.mp final)
        subst hi
        rw [aVisible (beyond last (List.getLast_mem _)).le le_rfl]
        have lastRead : (p :: rest).getLast? = some last := List.getLast?_eq_some_getLast (List.cons_ne_nil _ _)
        have sameFilter : bottom.filter (fun m => last.1 < m.1 && m.1 < y) =
            bottom.filter (fun m => last.1 < m.1) := by
          apply List.filter_congr
          intro m mem
          simp [(bounds m mem).2.1]
        simpa only [trailing, lastRead, gapBalance, balanceWhere, sameFilter] using tailZero
  have cRight {lo hi : Nat} (seg : (lo, hi) ∈ c.segments) : y < hi := by
    have point := (c.segment_endpoints_mem seg).2
    have width := c.segment_lt cOrdered seg
    have choices : hi = 0 ∨ (∃ m ∈ c.marks, m.1 = hi) ∨ hi = c.finish := by
      simpa [Run.points, or_assoc, c] using point
    rcases choices with rfl | ⟨m, mem, rfl⟩ | rfl
    · omega
    · have h := (suffixBounds m mem).1
      omega
    · change y < y + 2 + suffix.length
      omega
  have aRight : a.right = y := max_eq_right (Nat.le_of_lt (of_decide_eq_true aDir))
  have bRight : b.right = y := max_eq_left (Nat.zero_le y)
  have cFree {lo hi : Nat} (seg : (lo, hi) ∈ c.segments) :
      constrained [a,b] c lo hi ≠ true := by
    intro covered
    have width := c.segment_lt cOrdered seg
    obtain ⟨r, rm, _, _, beyond⟩ := (constrained_iff [a,b] c lo hi).mp covered (max y lo)
      (le_max_right ..) (max_lt (cRight seg) width)
    rcases List.mem_cons.mp rm with rfl | other
    · exact (le_max_left y lo).not_gt (aRight ▸ beyond)
    · obtain rfl := List.mem_singleton.mp other
      exact (le_max_left y lo).not_gt (bRight ▸ beyond)
  have conditions : RunConditions runs := by
    apply (RunConditions.iff_checks_against_lower _).mpr
    refine ⟨by simp [runs,a,b,c], ?_⟩
    intro s sm
    rcases List.mem_cons.mp sm with rfl | sm
    · rw [show belowHeight runs a.height = [b] by simp [belowHeight,runs,a,b,c]]
      refine ⟨aOrdered, ?_, fun _ _ seg _ => aBalance seg⟩
      intro m mm t tm _
      obtain rfl := List.mem_singleton.mp tm
      exact List.mem_reverse.mpr (sub.subset mm)
    · rcases List.mem_cons.mp sm with rfl | sm
      · rw [show belowHeight runs b.height = [] by simp [belowHeight,runs,a,b,c]]
        exact ⟨bOrdered, by simp, fun _ _ _ _ => rfl⟩
      · obtain rfl := List.mem_singleton.mp sm
        rw [show belowHeight runs c.height = [a,b] by simp [belowHeight,runs,a,b,c]]
        refine ⟨cOrdered, ?_, fun _ _ seg covered => (cFree seg covered).elim⟩
        intro m mm t tm covers
        have far := (suffixBounds m mm).1
        have right := of_decide_eq_true ((Bool.and_eq_true_iff.mp covers).2)
        rcases List.mem_cons.mp tm with rfl | other
        · rw [aRight] at right
          omega
        · obtain rfl := List.mem_singleton.mp other
          rw [bRight] at right
          omega
  have path : RunConnections runs := by
    refine ⟨?_, ?_, ?_⟩
    · simp [runs, stationAbscissas, a,b,c]
      omega
    · intro u v edge
      have edges : runs.zip runs.tail = [(a,b),(b,c)] := rfl
      rw [edges] at edge
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at edge
      rcases edge with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp [joins, aDir, bDir, runs, a,b,c]
      · simp [joins, bDir, cDir, runs, a,b,c, Run.covers, Run.left, Run.right,
          show p.1-1 ≠ 0 by omega, show y ≠ 0 by omega]
    · intro s sm m mm
      have miss (has : m ∈ bottom) : m.1 ∉ stationAbscissas runs := by
        have h := bounds m has
        simp [runs, stationAbscissas, a,b,c]
        omega
      rcases List.mem_cons.mp sm with rfl | sm
      · exact miss (sub.subset mm)
      · rcases List.mem_cons.mp sm with rfl | sm
        · exact miss (List.mem_reverse.mp mm)
        · obtain rfl := List.mem_singleton.mp sm
          have far := (suffixBounds m mm).1
          have endBefore := (suffixBounds m mm).2
          simp [runs, stationAbscissas, a,b,c]
          omega
  exact path.check conditions aDir

open RayMatching in
/-- Encode the ray labels of a valley run as compass junctions. -/
def valleyLabels (rays : List Ray) : List Junction :=
  rays.map (fun ray => if ray = .north then .north else .south)

open RayDiagram RayMatching in
/-- An anchored east-side match places the descent and the whole
valley with their endpoints at horizontal extremes. -/
private theorem valley_arrangement_has_extreme_finishes_and_capped_east {left middle : List Ray} (suffix : List Ray)
    {tailBalance : Int} (nonempty : left ≠ [])
    (alignment : Arrangable 0 tailBalance left.reverse middle) :
    let w := valleyLabels left ++ [Junction.east] ++ valleyLabels middle ++ [Junction.west] ++ valleyLabels suffix
    (∃ pre last, word (pre ++ [last]) = w ∧ check (pre ++ [last]) = true ∧
      (∀ s ∈ pre, s.height < last.height) ∧
      (∀ s ∈ pre, if last.forward then s.right ≤ last.finish else last.finish ≤ s.left)) ∧
    (∃ pre last, word (pre ++ [last]) = valleyLabels left ++ [.east] ++ valleyLabels middle ∧
      check (pre ++ [last]) = true ∧
      ∀ s ∈ pre, if last.forward then s.right ≤ last.finish else last.finish ≤ s.left) ∧
    ∀ first,
      (∃ layout : TunnelWallOrder first w.get,
        suffix = [] → ∀ i ≠ Fin.last w.length, InsideTunnel (wallInterval layout.wallRank i)
          (wallInterval layout.wallRank (Fin.last w.length))) ∧
      (suffix = [] → ∃ layout : TunnelWallOrder first (Fin.cases .east w.get), layout.InitialWallsSameRegion ∧
        ∀ i ≠ Fin.last (w.length+1), InsideTunnel (wallInterval layout.wallRank i)
          (wallInterval layout.wallRank (Fin.last (w.length+1)))) := by
  let bottom := (descendingValleyMarks middle).reverse
  let y := 3*(middle.length+1)
  have ordered : bottom.Pairwise (fun a b => a.1 < b.1) := by
    apply List.pairwise_reverse.mpr
    exact List.pairwise_map.mp (descendingValleyMarks_ordered middle)
  have labels : ∀ rays, (descendingValleyMarks rays).map Prod.snd = rays := by
    intro rays
    induction rays with
    | nil => rfl
    | cons ray rays ih => simp [descendingValleyMarks, ih]
  have grid : ∀ rays m, m ∈ descendingValleyMarks rays → m.1 % 3 = 0 := by
    intro rays
    induction rays with
    | nil => simp [descendingValleyMarks]
    | cons ray rays ih =>
      intro m mem
      rcases List.mem_cons.mp mem with rfl | rest
      · change (3*(rays.length+1))%3 = 0
        omega
      · exact ih m rest
  have read : bottom.map Prod.snd = middle.reverse := by simp [bottom, List.map_reverse, labels]
  have reversed : Arrangable tailBalance 0 left middle.reverse := by
    simpa only [List.reverse_reverse] using alignment.reverse
  obtain ⟨top, projection, positions, ends, gaps⟩ := reversed.positioned bottom read ordered
  cases top with
  | nil => exact (nonempty projection.symm).elim
  | cons p rest =>
    let a : Run := ⟨p.1-1,y,1,p :: rest⟩
    let b : Run := ⟨y,0,0,bottom.reverse⟩
    let c : Run := ⟨0,y+2+suffix.length,2,ascendingValleyMarks (y+2) suffix⟩
    have bounds (m : Mark) (mem : m ∈ bottom) : 3 ≤ m.1 ∧ m.1 < y ∧ m.1 % 3 = 0 := by
      have data := descendingValleyMarks_bounds middle m (List.mem_reverse.mp mem)
      exact ⟨data.1, by dsimp [y]; omega, grid middle m (List.mem_reverse.mp mem)⟩
    change leading (p :: rest) bottom = tailBalance ∧ trailing (p :: rest) bottom = 0 at ends
    have checked : check ([a,b] ++ [c]) = true :=
      wordCheck_of_positioned_valley p rest bottom y suffix positions ordered bounds ends.2 gaps
    have labelsOfMarks (marks : List Mark) :
        marks.map (fun m => if m.2 = .north then Junction.north else .south) =
        (marks.map Prod.snd).map (fun ray => if ray = .north then Junction.north else .south) := by
      rw [List.map_map]
      rfl
    have readBottom : (bottom.reverse.map Prod.snd) = middle := by simp [List.map_reverse, read]
    have readWord : word ([a,b] ++ [c]) =
        left.map (fun ray => if ray = .north then Junction.north else .south) ++ [.east] ++
          middle.map (fun ray => if ray = .north then Junction.north else .south) ++ [.west] ++
          suffix.map (fun ray => if ray = .north then Junction.north else .south) := by
      simp [word, a,b,c, labelsOfMarks (p :: rest), labelsOfMarks bottom.reverse,
        labelsOfMarks (ascendingValleyMarks (y+2) suffix), (ascendingValleyMarks_data (y+2) suffix).1,
        projection, readBottom, List.append_assoc]
    change word ([a,b] ++ [c]) =
      valleyLabels left ++ [Junction.east] ++ valleyLabels middle ++ [Junction.west] ++ valleyLabels suffix at readWord
    rw [← readWord]
    have bottomFirst : ∃ m ∈ bottom, m.1 = 3 := by
      have has : ∀ rays : List Ray, rays ≠ [] → ∃ m ∈ descendingValleyMarks rays, m.1 = 3 := by
        intro rays
        induction rays with
        | nil => simp
        | cons ray rest ih =>
          intro _
          cases rest with
          | nil => exact ⟨(3, ray), List.mem_cons_self, rfl⟩
          | cons next rest =>
            obtain ⟨m, hm, eq⟩ := ih (by simp)
            exact ⟨m, List.mem_cons_of_mem _ hm, eq⟩
      have middleNonempty : middle ≠ [] := by
        intro eq
        have mem := positions.subset (List.mem_cons_self : p ∈ p :: rest)
        simp [bottom, eq, descendingValleyMarks] at mem
      obtain ⟨m, hm, eq⟩ := has middle middleNonempty
      exact ⟨m, List.mem_reverse.mpr hm, eq⟩
    have high (s : Run) (mem : s ∈ [a,b]) : s.height < c.height := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl
      · exact (by decide : (1 : Nat) < 2)
      · exact (by decide : (0 : Nat) < 2)
    refine ⟨⟨[a,b], c, rfl, checked, high, ?_⟩, ⟨[a],b,?_,?_,?_⟩, fun first => ?_⟩
    · intro s mem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
      have yPositive : 0 < y := by dsimp [y]; omega
      have firstMarker := (bounds p (positions.subset List.mem_cons_self)).2.1
      rcases mem with rfl | rfl <;>
        simp [a, b, c, Run.forward, Run.right, yPositive] <;> omega
    · simp [word, a,b, labelsOfMarks (p :: rest), labelsOfMarks bottom.reverse, projection, readBottom,
        List.append_assoc, valleyLabels]
    · exact check_prefix_of_no_lower_overlap checked (by simp) (by
        intro r rm s sm lower
        obtain rfl := List.mem_singleton.mp sm
        exact ((high r rm).not_gt lower).elim)
    · intro s mem
      obtain rfl := List.mem_singleton.mp mem
      simp [b, Run.forward]
    · obtain ⟨⟨layout,encloses⟩,addEast⟩ := exists_layout_of_positioned_valley_with_capped_east first p rest bottom c.marks y c.finish
        positions bounds bottomFirst
        (fun m mm => (Nat.lt_add_of_pos_right (by decide : 0 < 2)).trans_le
          ((ascendingValleyMarks_data (y+2) suffix).2.2 m mm).1)
        (by dsimp [c]; omega) checked
      exact ⟨⟨layout,fun empty => encloses (by simp [c,empty,ascendingValleyMarks])⟩,
        fun empty => addEast (by simp [c,empty,ascendingValleyMarks])⟩

open RayDiagram RayMatching in
/-- An anchored east-side match places the descent and the whole
valley with their endpoints at horizontal extremes. -/
theorem valley_arrangement_has_extreme_finishes {left middle : List Ray} (suffix : List Ray)
    {tailBalance : Int} (nonempty : left ≠ [])
    (alignment : Arrangable 0 tailBalance left.reverse middle) :
    let w := valleyLabels left ++ [Junction.east] ++ valleyLabels middle ++ [Junction.west] ++ valleyLabels suffix
    (∃ pre last, word (pre ++ [last]) = w ∧ check (pre ++ [last]) = true ∧
      (∀ s ∈ pre, s.height < last.height) ∧
      (∀ s ∈ pre, if last.forward then s.right ≤ last.finish else last.finish ≤ s.left)) ∧
    (∃ pre last, word (pre ++ [last]) = valleyLabels left ++ [.east] ++ valleyLabels middle ∧
      check (pre ++ [last]) = true ∧
      ∀ s ∈ pre, if last.forward then s.right ≤ last.finish else last.finish ≤ s.left) ∧
    ∀ first, ∃ layout : TunnelWallOrder first w.get,
      suffix = [] → ∀ i ≠ Fin.last w.length, InsideTunnel (wallInterval layout.wallRank i)
        (wallInterval layout.wallRank (Fin.last w.length)) := by
  obtain ⟨both,single,layouts⟩ :=
    valley_arrangement_has_extreme_finishes_and_capped_east suffix nonempty alignment
  exact ⟨both,single,fun first => (layouts first).1⟩

open RayMatching in
/-- A left-arm match supplies a capped order for the double descent
beginning at its first east turn. -/
theorem valley_arrangement_has_capped_east {left middle : List Ray} {tailBalance : Int}
    (nonempty : left ≠ []) (alignment : Arrangable 0 tailBalance left.reverse middle) (first : Bool) :
    let seed := [.east] ++ (valleyLabels left ++ [.east] ++ valleyLabels middle) ++ [.west]
    ∃ layout : TunnelWallOrder first seed.get, layout.InitialWallsSameRegion ∧
      ∀ i ≠ Fin.last seed.length, InsideTunnel (wallInterval layout.wallRank i)
        (wallInterval layout.wallRank (Fin.last seed.length)) := by
  intro seed
  obtain ⟨_,_,layouts⟩ :=
    valley_arrangement_has_extreme_finishes_and_capped_east [] nonempty alignment
  obtain ⟨layout,region,encloses⟩ := (layouts first).2 rfl
  let core := valleyLabels left ++ [.east] ++ valleyLabels middle ++ [.west] ++ valleyLabels []
  have tag : seed = .east :: core := by simp [seed,core,valleyLabels,List.append_assoc]
  have labels : Fin.cases .east core.get = (Junction.east :: core).get := by
    funext j
    cases j using Fin.cases <;> rfl
  let ready (letters : Fin (core.length+1) → Junction) := ∃ layout : TunnelWallOrder first letters,
    layout.InitialWallsSameRegion ∧ ∀ i ≠ Fin.last (core.length+1),
      InsideTunnel (wallInterval layout.wallRank i) (wallInterval layout.wallRank (Fin.last (core.length+1)))
  have witness : ready (Fin.cases .east core.get) := ⟨layout,region,encloses⟩
  let capped (w : List Junction) := ∃ layout : TunnelWallOrder first w.get,
    layout.InitialWallsSameRegion ∧ ∀ i ≠ Fin.last w.length,
      InsideTunnel (wallInterval layout.wallRank i) (wallInterval layout.wallRank (Fin.last w.length))
  change capped seed
  have result : ready (Junction.east :: core).get := labels ▸ witness
  exact tag.symm ▸ (show capped (Junction.east :: core) from result)

open RayDiagram RayMatching in
/-- An anchored east-side match leaves the opposite outer run highest.
With no rays on that last run, its only tunnel contains the whole prefix. -/
theorem valley_arrangement_has_diagram_and_stack {left middle : List Ray} (suffix : List Ray)
    {tailBalance : Int} (nonempty : left ≠ []) (alignment : Arrangable 0 tailBalance left.reverse middle) :
    let w := valleyLabels left ++ [Junction.east] ++ valleyLabels middle ++ [Junction.west] ++ valleyLabels suffix
    (∃ pre last, word (pre ++ [last]) = w ∧ check (pre ++ [last]) = true ∧
      ∀ s ∈ pre, s.height < last.height) ∧
    ∀ first, ∃ layout : TunnelWallOrder first w.get,
      suffix = [] → ∀ i ≠ Fin.last w.length, InsideTunnel (wallInterval layout.wallRank i)
        (wallInterval layout.wallRank (Fin.last w.length)) := by
  intro w
  obtain ⟨⟨pre,last,read,checked,highest,_⟩,_,layout⟩ :=
    valley_arrangement_has_extreme_finishes suffix nonempty alignment
  exact ⟨⟨pre,last,read,checked,highest⟩,layout⟩

open RayMatching in
/-- A full outer-run match with balanced gaps supplies a checked drawing
for any unmatched middle tail and any opposite outer run. -/
theorem solveWordCached_of_valley_arrangable {left middle : List Ray} (suffix : List Ray)
    {tailBalance : Int} (nonempty : left ≠ [])
    (alignment : Arrangable 0 tailBalance left.reverse middle) :
    solveWordCached
      (left.map (fun ray => if ray = .north then Junction.north else .south) ++ [.east] ++
        middle.map (fun ray => if ray = .north then Junction.north else .south) ++ [.west] ++
        suffix.map (fun ray => if ray = .north then Junction.north else .south)) = true :=
  by
    obtain ⟨pre, last, read, valid, _⟩ := (valley_arrangement_has_diagram_and_stack suffix nonempty alignment).1
    exact (AcceptedGap.solveWordCached_iff_diagram _).mpr ⟨pre ++ [last], read, valid⟩

open RayMatching in
/-- A complete match at the east turn constructs a flat stack with any
opposite outer run. -/
theorem flatFoldable_of_valley_arrangable {left middle : List Ray} (suffix : List Ray)
    {tailBalance : Int} (nonempty : left ≠ [])
    (alignment : Arrangable 0 tailBalance left.reverse middle) (first : Bool) :
    FlatFoldable (Assignment.fromJunctions first
      (valleyLabels left ++ [Junction.east] ++ valleyLabels middle ++ [Junction.west] ++ valleyLabels suffix).get) :=
  by
    obtain ⟨layout, _⟩ := (valley_arrangement_has_diagram_and_stack suffix nonempty alignment).2 first
    exact (flatFoldable_iff_tunnelWallOrder _ _).mpr ⟨layout⟩

open RayMatching in
/-- A singleton outer ray can be matched after a balanced prefix
of the middle run. -/
theorem solveWordCached_of_balanced_valley_match
    (label : Ray) (lead middle suffix : List Ray) (balanced : balance lead = 0) :
    solveWordCached
      ([if label = .north then Junction.north else .south, .east] ++
        lead.map (fun ray => if ray = .north then Junction.north else .south) ++
        [if label = .north then Junction.north else .south] ++
        middle.map (fun ray => if ray = .north then Junction.north else .south) ++
        [.west] ++ suffix.map (fun ray => if ray = .north then Junction.north else .south)) = true := by
  have alignment : Arrangable 0 (balance middle) [label].reverse (lead ++ label :: middle) :=
    .matchRay balanced (.done (by simp))
  simpa [List.append_assoc] using
    solveWordCached_of_valley_arrangable suffix (List.cons_ne_nil _ _) alignment

open RayDiagram RayMatching in
private theorem fullRun_arrangable {runs : List Run} {a b : Run}
    (checked : check runs = true) (face : Facing runs a b a.left a.right)
    (nonempty : a.marksLeftToRight ≠ []) :
    let top := a.marksLeftToRight
    let bottom := b.marksLeftToRight
    Arrangable (leading top bottom) (trailing top bottom) (top.map Prod.snd) (bottom.map Prod.snd) ∧
    (a.left = b.left → leading top bottom = 0) ∧
    (a.right = b.right → trailing top bottom = 0) := by
  let top := a.marksLeftToRight
  let bottom := b.marksLeftToRight
  change Arrangable (leading top bottom) (trailing top bottom) (top.map Prod.snd) (bottom.map Prod.snd) ∧
    (a.left = b.left → leading top bottom = 0) ∧ (a.right = b.right → trailing top bottom = 0)
  have aOrdered := List.all_eq_true.mp (ordered_of_check checked) a face.top_mem
  have bOrdered := List.all_eq_true.mp (ordered_of_check checked) b face.bottom_mem
  have inside (r : Run) (ordered : r.wellOrdered = true) {m : Mark} (mem : m ∈ r.marksLeftToRight) :
      r.left < m.1 ∧ m.1 < r.right := by
    apply r.mark_inside ordered
    cases head : r.forward <;> simpa [Run.marksLeftToRight, head] using mem
  have boundsA := @inside a aOrdered
  have boundsB := @inside b bOrdered
  let window (m : Mark) := b.left < m.1 && m.1 < b.right
  have allA : top.filter window = top := by
    apply List.filter_eq_self.mpr
    intro m mem
    have lower := face.bottom_left.trans_lt (boundsA mem).1
    have upper := (boundsA mem).2.trans_le face.bottom_right
    simp [window, lower, upper]
  have allB : bottom.filter window = bottom := by
    apply List.filter_eq_self.mpr
    intro m mem
    simp [window, (boundsB mem).1, (boundsB mem).2]
  have matching : top.Sublist bottom := by
    have sub := strip_sublist checked face.top_mem face.bottom_mem face.below b.left b.right
      (fun _ lo hi => by simp [Run.covers, lo.le, hi.le])
    change (top.filter window).Sublist (bottom.filter window) at sub
    rwa [allA, allB] at sub
  have balanced {lo hi : Nat} (seg : (lo,hi) ∈ a.segments) (loB : a.left ≤ lo) (hiB : hi ≤ a.right) :
      gapBalance lo hi bottom = 0 := by
    have cover : constrained runs a lo hi = true := (constrained_iff _ _ _ _).mpr
      (fun x lower upper => ⟨b, face.bottom_mem, face.below, face.bottom_left.trans (loB.trans lower),
        upper.trans_le (hiB.trans face.bottom_right)⟩)
    have net := balance_of_check checked face.top_mem seg cover
    rw [face.visibleBalance_eq checked loB hiB] at net
    cases head : b.forward <;>
      simpa [bottom, Run.marksLeftToRight, head, gapBalance, balanceWhere,
        List.filter_reverse, List.map_reverse, balance_reverse] using net
  have segments : a.segments = a.pointsLeftToRight.zip a.pointsLeftToRight.tail := rfl
  have internal {p q : Mark} (pair : (p,q) ∈ top.zip top.tail) :
      (p.1,q.1) ∈ a.segments := by
    obtain ⟨before, after, xs⟩ := (adjacent_iff top p q).mp pair
    rw [segments]
    apply (adjacent_iff _ _ _).mpr
    refine ⟨a.left :: before.map Prod.fst, after.map Prod.fst ++ [a.right], ?_⟩
    rw [Run.pointsLeftToRight_eq, ← show top = a.marksLeftToRight from rfl, xs]
    simp [List.append_assoc]
  refine ⟨positioned_arrangable (a.marks_increasing aOrdered) (b.marks_increasing bOrdered) matching
    (fun (p,q) mem => balanced (internal mem) (boundsA (List.of_mem_zip mem).1).1.le
      (boundsA (List.mem_of_mem_tail (List.of_mem_zip mem).2)).2.le), ?_, ?_⟩
  · intro shared
    cases casesTop : top with
    | nil => exact (nonempty casesTop).elim
    | cons p rest =>
      have endpoint : (a.left,p.1) ∈ a.segments := by
        rw [segments, Run.pointsLeftToRight_eq, ← show top = a.marksLeftToRight from rfl, casesTop]
        simp
      have hasP : p ∈ top := casesTop.symm ▸ List.mem_cons_self
      have value := balanced endpoint le_rfl (boundsA hasP).2.le
      have same : bottom.filter (fun m => a.left < m.1 && m.1 < p.1) =
          bottom.filter (fun m => m.1 < p.1) := by
        apply List.filter_congr
        intro m mem
        simp [shared, (boundsB mem).1]
      simpa only [leading, gapBalance, balanceWhere, same] using value
  · intro shared
    let p := top.getLast nonempty
    have found : top.getLast? = some p := List.getLast?_eq_some_getLast nonempty
    have hasP : p ∈ top := List.getLast_mem _
    have endpoint : (p.1,a.right) ∈ a.segments := by
      have notEmpty : top.map Prod.fst ≠ [] := by simpa using nonempty
      have endPoint : (p.1,a.right) ∈ (top.map Prod.fst ++ [a.right]).zip (top.map Prod.fst ++ [a.right]).tail := by
        rw [zip_adjacent_snoc _ _ notEmpty]
        simp [p]
      rw [segments, Run.pointsLeftToRight_eq, ← show top = a.marksLeftToRight from rfl]
      obtain ⟨u, us, read⟩ := List.exists_cons_of_ne_nil notEmpty
      rw [read] at endPoint ⊢
      exact List.mem_cons_of_mem _ endPoint

    have value := balanced endpoint (boundsA hasP).1.le le_rfl
    have same : bottom.filter (fun m => p.1 < m.1 && m.1 < a.right) =
        bottom.filter (fun m => p.1 < m.1) := by
      apply List.filter_congr
      intro m mem
      simp [shared, (boundsB mem).2]
    simpa only [trailing, found, gapBalance, balanceWhere, same] using value

open RayDiagram RayMatching in
private theorem three_runs_arranged {a b c : Run}
    (checked : check [a,b,c] = true)
    (east : b.height < a.height) (west : b.height < c.height)
    (left : a.marks ≠ []) :
    (∃ v, Arrangable 0 v (a.marks.map Prod.snd).reverse (b.marks.map Prod.snd)) ∨
      (c.height < a.height ∧ a.covers c.finish = true ∧
        (c.marks ≠ [] → ∃ v, Arrangable 0 v (c.marks.map Prod.snd) (b.marks.map Prod.snd).reverse)) := by
  have simple := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp checked).1).1
  have aDir : a.forward = true := by
    simp only [simpleCenterline, Bool.and_eq_true] at simple
    exact simple.1.1.1.1.1.2
  have ab := joins_of_check checked (show (a,b) ∈ [a,b,c].zip [a,b,c].tail from List.mem_cons_self)
  have bc := joins_of_check checked (show (b,c) ∈ [a,b,c].zip [a,b,c].tail from
    List.mem_cons_of_mem _ List.mem_cons_self)
  simp only [joins, Bool.and_eq_true, bne_iff_ne, beq_iff_eq, List.all_eq_true] at ab bc
  have bDir : b.forward = false := Bool.eq_false_iff.mpr (aDir ▸ ab.1.2).symm
  have cDir : c.forward = true := by
    cases d : c.forward
    · exact (bc.1.2 (bDir.trans d.symm)).elim
    · rfl
  have ha : a.start < a.finish := of_decide_eq_true aDir
  have hb : b.finish ≤ b.start := Nat.le_of_not_gt (of_decide_eq_false bDir)
  have hc : c.start < c.finish := of_decide_eq_true cDir
  have aLeft : a.left = a.start := Nat.min_eq_left ha.le
  have aRight : a.right = a.finish := Nat.max_eq_right ha.le
  have bLeft : b.left = b.finish := Nat.min_eq_right hb
  have bRight : b.right = b.start := Nat.max_eq_left hb
  have cLeft : c.left = c.start := Nat.min_eq_left hc.le
  have cRight : c.right = c.finish := Nat.max_eq_right hc.le
  have sharedRight : a.right = b.right := aRight.trans (ab.1.1.trans bRight.symm)
  have sharedLeft : c.left = b.left := cLeft.trans (bc.1.1.symm.trans bLeft.symm)
  have heights := heights_nodup_of_check checked
  have distinct : a.height ≠ c.height := by
    have clear := (List.nodup_cons.mp heights).1
    exact fun eq => clear (by simp [eq])
  have leftFit (startsInside : b.left ≤ a.left)
      (noIntervening : b.height < c.height → c.height < a.height →
        ∀ x, a.left < x → x < a.right → c.covers x = false) :
      ∃ v, Arrangable 0 v (a.marks.map Prod.snd).reverse (b.marks.map Prod.snd) := by
    have face : Facing [a,b,c] a b a.left a.right :=
      ⟨by simp, by simp, east, le_rfl, le_rfl, startsInside, sharedRight.le, by
        intro u mem lo hi x start finish
        simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
        rcases mem with rfl | rfl | rfl
        · omega
        · omega
        · exact noIntervening lo hi x start finish⟩
    obtain ⟨arranged, _, trailingZero⟩ := fullRun_arrangable checked face
      (by simpa [Run.marksLeftToRight, aDir] using left)
    have zero := trailingZero sharedRight
    have flipped := arranged.reverse
    rw [zero] at flipped
    exact ⟨_, by simpa [Run.marksLeftToRight, aDir, bDir, List.map_reverse] using flipped⟩
  rcases lt_or_gt_of_ne distinct with aLow | cLow
  · have noCover : a.covers b.finish = false := by
      simpa [Nat.min_eq_left west.le, Nat.max_eq_right west.le, east, aLow] using bc.2 a (by simp)
    have staysInside : b.left ≤ a.left := by
      rw [bLeft, aLeft]
      by_contra! h
      have endAfter : b.finish ≤ a.finish := hb.trans ab.1.1.ge
      have cover : a.covers b.finish = true := by simp [Run.covers, aLeft, aRight, h.le, endAfter]
      exact (Bool.false_ne_true (noCover.symm.trans cover)).elim
    exact Or.inl (leftFit staysInside (fun _ hi _ _ _ => (aLow.not_gt hi).elim))
  · have noCover : c.covers a.finish = false := by
      simpa [Nat.min_eq_right east.le, Nat.max_eq_left east.le, west, cLow] using ab.2 c (by simp)
    have staysInside : c.right ≤ b.right := by
      rw [cRight, bRight]
      by_contra! h
      have startBefore : c.start ≤ a.finish := bc.1.1.symm.le.trans (hb.trans ab.1.1.ge)
      have endCovered : a.finish ≤ c.finish := ab.1.1.trans_le h.le
      have cover : c.covers a.finish = true := by simp [Run.covers, cLeft, cRight, startBefore, endCovered]
      exact (Bool.false_ne_true (noCover.symm.trans cover)).elim
    by_cases covered : a.covers c.finish = true
    swap
    · have leftOf : c.right < a.left := by
        have ending : c.finish ≤ a.right := cRight.symm.trans_le (staysInside.trans_eq sharedRight.symm)
        by_contra! start
        exact covered (by simp [Run.covers, cRight ▸ start, ending])
      have cWidth : c.left < c.right := by simpa only [cLeft, cRight] using hc
      have startsInside : b.left ≤ a.left := sharedLeft.symm.le.trans (cWidth.le.trans leftOf.le)
      exact Or.inl (leftFit startsInside (fun _ _ x start _ => by
        have outside : ¬ x ≤ c.right := (leftOf.trans start).not_ge
        simp [Run.covers, outside]))
    refine Or.inr ⟨cLow, covered, fun right => ?_⟩
    have face : Facing [a,b,c] c b c.left c.right := by
      refine ⟨by simp, by simp, west, le_rfl, le_rfl, sharedLeft.ge, staysInside, ?_⟩
      intro u mem lo hi x _ _
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl | rfl <;> omega
    obtain ⟨arranged, leadingZero, _⟩ := fullRun_arrangable checked face
      (by simpa [Run.marksLeftToRight, cDir] using right)
    have zero := leadingZero sharedLeft
    rw [zero] at arranged
    exact ⟨_, by simpa [Run.marksLeftToRight, cDir, bDir, List.map_reverse] using arranged⟩

open RayDiagram RayMatching in
private theorem valleyLabels_isRay {rays : List Ray} {j : Junction} (mem : j ∈ valleyLabels rays) :
    j.switchWalls = true := by
  obtain ⟨r, _, rfl⟩ := List.mem_map.mp mem
  cases r <;> rfl

open RayMatching in
private theorem valleyLabels_injective : Function.Injective valleyLabels := by
  intro xs ys same
  apply (List.map_inj_right _).mp same
  intro a b
  cases a <;> cases b <;> simp

private theorem ray_prefix_eq {x y xs ys : List Junction} {a b : Junction}
    (tx : a.switchWalls = false) (ty : b.switchWalls = false)
    (rx : ∀ j ∈ x, j.switchWalls = true) (ry : ∀ j ∈ y, j.switchWalls = true)
    (same : x ++ a :: xs = y ++ b :: ys) : x = y ∧ a = b ∧ xs = ys := by
  induction x generalizing y with
  | nil =>
    cases y with
    | nil =>
      obtain ⟨head, later⟩ := List.cons.inj same
      exact ⟨rfl, head, later⟩
    | cons t y =>
      have head := (List.cons.inj same).1
      have mismatch := ry t List.mem_cons_self
      rw [← head, tx] at mismatch
      contradiction
  | cons t x ih =>
    cases y with
    | nil =>
      have head := (List.cons.inj same).1
      have isRay := rx t List.mem_cons_self
      rw [head, ty] at isRay
      contradiction
    | cons u y =>
      obtain ⟨head, tail⟩ := List.cons.inj same
      obtain ⟨eq, mark, later⟩ := ih (fun j h => rx j (List.mem_cons_of_mem _ h))
        (fun j h => ry j (List.mem_cons_of_mem _ h)) tail
      exact ⟨congrArg₂ List.cons head eq, mark, later⟩

open RayDiagram RayMatching in
private theorem word_eq_markLabels (a : Run) (rs : List Run) :
    word (a :: rs) = valleyLabels (a.marks.map Prod.snd) ++
      (match rs with | [] => [] | b :: _ => [if b.height < a.height then .east else .west]) ++ word rs := by
  cases rs <;> simp [word, valleyLabels, List.map_map, Function.comp_def]

open RayDiagram RayMatching in
private theorem word_turn_count (runs : List Run) :
    (word runs).countP (fun j => !j.switchWalls) = runs.length - 1 := by
  induction runs with
  | nil => rfl
  | cons a rs ih =>
    have noTurn : (valleyLabels (a.marks.map Prod.snd)).countP (fun j => !j.switchWalls) = 0 :=
      List.countP_eq_zero.mpr (fun _ mem => by simp [valleyLabels_isRay mem])
    rw [word_eq_markLabels, List.countP_append, List.countP_append, noTurn, ih]
    cases rs with
    | nil => rfl
    | cons b rs =>
      have turn : (!(if b.height < a.height then Junction.east else .west).switchWalls) = true := by split <;> rfl
      simp only [List.countP_cons, turn, ↓reduceIte, List.countP_nil, Nat.zero_add, List.length_cons]
      omega

open RayDiagram RayMatching in
private theorem read_two_turn_valley {runs : List Run} {left middle right : List Ray}
    (checked : check runs = true)
    (read : word runs = valleyLabels left ++ .east :: valleyLabels middle ++ .west :: valleyLabels right) :
    ∃ a b c : Run, runs = [a,b,c] ∧ b.height < a.height ∧ b.height < c.height ∧
      a.marks.map Prod.snd = left ∧ b.marks.map Prod.snd = middle ∧ c.marks.map Prod.snd = right := by
  have count (rays : List Ray) : (valleyLabels rays).countP (fun j => !j.switchWalls) = 0 :=
    List.countP_eq_zero.mpr (fun _ mem => by simp [valleyLabels_isRay mem])
  have turns := word_turn_count runs
  rw [read, List.countP_append, List.countP_cons, List.countP_append, List.countP_cons,
    count, count, count] at turns
  have length : runs.length = 3 := by simp [Junction.switchWalls] at turns; omega
  rcases runs with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, excess⟩⟩⟩⟩
  all_goals simp only [List.length_nil, List.length_cons] at length
  all_goals try omega
  simp only [word_eq_markLabels a (b :: c :: []), List.append_assoc, List.singleton_append] at read
  have first := ray_prefix_eq (a := if b.height < a.height then .east else .west) (b := .east)
    (by split <;> rfl) rfl (fun _ => valleyLabels_isRay) (fun _ => valleyLabels_isRay) read
  have more := first.2.2
  simp only [word_eq_markLabels b [c], List.append_assoc, List.singleton_append] at more
  have second := ray_prefix_eq (a := if c.height < b.height then .east else .west) (b := .west)
    (by split <;> rfl) rfl (fun _ => valleyLabels_isRay) (fun _ => valleyLabels_isRay) more
  refine ⟨a,b,c,rfl,?_,?_,?_,?_,?_⟩
  · have isEast := first.2.1
    split at isEast <;> simp_all
  · have isWest := second.2.1
    have distinct := (List.nodup_cons.mp (List.nodup_cons.mp (heights_nodup_of_check checked)).2).1
    have noEq : b.height ≠ c.height := fun eq => distinct (by simp [eq])
    split at isWest
    · contradiction
    · omega
  · exact valleyLabels_injective first.1
  · exact valleyLabels_injective second.1
  · apply valleyLabels_injective
    simpa [word, valleyLabels, List.map_map, Function.comp_def] using second.2.2

open RayDiagram RayMatching in
/-- Read the four runs of a descent, ascent, and descent. -/
theorem read_three_turn_rays {runs : List Run} {left middle ascent right : List Ray}
    (checked : check runs = true)
    (read : word runs = valleyLabels left ++ .east :: valleyLabels middle ++ .west :: valleyLabels ascent ++ .east :: valleyLabels right) :
    ∃ a b c d : Run, runs = [a,b,c,d] ∧ b.height < a.height ∧ b.height < c.height ∧
      d.height < c.height ∧ a.marks.map Prod.snd = left ∧ b.marks.map Prod.snd = middle ∧
      c.marks.map Prod.snd = ascent ∧ d.marks.map Prod.snd = right := by
  have count (rays : List Ray) : (valleyLabels rays).countP (fun j => !j.switchWalls) = 0 :=
    List.countP_eq_zero.mpr (fun _ mem => by simp [valleyLabels_isRay mem])
  have turns := word_turn_count runs
  rw [read, List.countP_append, List.countP_cons, List.countP_append, List.countP_cons, List.countP_append, List.countP_cons,
    count, count, count, count] at turns
  have length : runs.length = 4 := by simp [Junction.switchWalls] at turns; omega
  rcases runs with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, rest⟩⟩⟩⟩
  all_goals simp only [List.length_nil, List.length_cons] at length
  all_goals try omega
  have empty : rest = [] := List.length_eq_zero_iff.mp (by omega)
  subst rest
  simp only [word_eq_markLabels a (b :: c :: d :: []), List.append_assoc, List.singleton_append] at read
  have first := ray_prefix_eq (a := if b.height < a.height then .east else .west) (b := .east)
    (by split <;> rfl) rfl (fun _ => valleyLabels_isRay) (fun _ => valleyLabels_isRay) read
  have afterFirst := first.2.2
  simp only [word_eq_markLabels b [c,d], List.append_assoc, List.singleton_append] at afterFirst
  have second := ray_prefix_eq (a := if c.height < b.height then .east else .west) (b := .west)
    (by split <;> rfl) rfl (fun _ => valleyLabels_isRay) (fun _ => valleyLabels_isRay) afterFirst
  have afterSecond := second.2.2
  simp only [word_eq_markLabels c [d], List.append_assoc, List.singleton_append] at afterSecond
  have third := ray_prefix_eq (a := if d.height < c.height then .east else .west)
    (b := .east) (by split <;> rfl) rfl (fun _ => valleyLabels_isRay) (fun _ => valleyLabels_isRay) afterSecond
  refine ⟨a,b,c,d,rfl,?_,?_,?_,valleyLabels_injective first.1,valleyLabels_injective second.1,?_,?_⟩
  · have kind := first.2.1
    split at kind <;> simp_all
  · have kind := second.2.1
    have distinct := (List.nodup_cons.mp (List.nodup_cons.mp (heights_nodup_of_check checked)).2).1
    have noEq : b.height ≠ c.height := fun eq => distinct (by simp [eq])
    split at kind
    · contradiction
    · omega
  · have kind := third.2.1
    split at kind <;> simp_all
  · exact valleyLabels_injective third.1
  · apply valleyLabels_injective
    simpa [word, valleyLabels, List.map_map, Function.comp_def] using third.2.2

open RayDiagram RayMatching in
/-- Read the four runs of a descent, ascent, and descent with no
rays between the ascent and the second descent. -/
theorem read_three_turn_valley {runs : List Run} {left middle right : List Ray}
    (checked : check runs = true)
    (read : word runs = valleyLabels left ++ .east :: valleyLabels middle ++ .west :: .east :: valleyLabels right) :
    ∃ a b c d : Run, runs = [a,b,c,d] ∧ b.height < a.height ∧ b.height < c.height ∧
      d.height < c.height ∧ a.marks.map Prod.snd = left ∧ b.marks.map Prod.snd = middle ∧
      c.marks = [] ∧ d.marks.map Prod.snd = right := by
  obtain ⟨a,b,c,d,runList,east,west,lastEast,leftRead,middleRead,empty,rightRead⟩ :=
    read_three_turn_rays (ascent := []) checked (by simpa [valleyLabels] using read)
  exact ⟨a,b,c,d,runList,east,west,lastEast,leftRead,middleRead,List.map_eq_nil_iff.mp empty,rightRead⟩

open RayMatching in
private theorem reverseWord_valleyLabels (rays : List Ray) :
    reverseWord (valleyLabels rays) = valleyLabels rays.reverse := by
  unfold reverseWord valleyLabels
  rw [← List.map_reverse, List.map_map]
  apply List.map_congr_left
  intro ray _
  cases ray <;> rfl

open RayDiagram RayMatching in
/-- A two-turn valley with rays on both outer runs admits a checked
drawing exactly when one outer run matches in full to the middle,
with balance zero in the gaps towards its shared turn. -/
theorem solveWordCached_iff_arrangable_valley (left middle right : List Ray)
    (nonemptyLeft : left ≠ []) (nonemptyRight : right ≠ []) :
    solveWordCached
      (left.map (fun ray => if ray = .north then Junction.north else .south) ++ [.east] ++
        middle.map (fun ray => if ray = .north then Junction.north else .south) ++ [.west] ++
        right.map (fun ray => if ray = .north then Junction.north else .south)) = true ↔
      (∃ v, Arrangable 0 v left.reverse middle) ∨
        (∃ v, Arrangable 0 v right middle.reverse) := by
  let original := valleyLabels left ++ [.east] ++ valleyLabels middle ++ [.west] ++ valleyLabels right
  change solveWordCached original = true ↔ _
  constructor
  · intro accepted
    obtain ⟨runs, reads, checked⟩ := (AcceptedGap.solveWordCached_iff_diagram _).mp accepted
    have reads' : word runs = valleyLabels left ++ .east :: valleyLabels middle ++ .west :: valleyLabels right := by
      simpa only [original, List.append_assoc, List.singleton_append] using reads
    obtain ⟨a,b,c,rfl,east,west,ra,rb,rc⟩ := read_two_turn_valley checked reads'
    have neA : a.marks ≠ [] := fun eq => nonemptyLeft (ra.symm.trans (eq ▸ rfl))
    have neC : c.marks ≠ [] := fun eq => nonemptyRight (rc.symm.trans (eq ▸ rfl))
    rcases three_runs_arranged checked east west neA with leftFits | ⟨_, _, rightFits⟩
    · exact Or.inl (by simpa only [ra, rb] using leftFits)
    · exact Or.inr (by simpa only [rb, rc] using rightFits neC)
  · rintro (⟨v, leftFits⟩ | ⟨v, rightFits⟩)
    · exact solveWordCached_of_valley_arrangable right nonemptyLeft leftFits
    · have rightReversed : right.reverse ≠ [] := by simpa using nonemptyRight
      have alignment : Arrangable 0 v right.reverse.reverse middle.reverse := by
        simpa only [List.reverse_reverse] using rightFits
      have accepted := solveWordCached_of_valley_arrangable left.reverse rightReversed alignment
      have reflected : reverseWord original = valleyLabels right.reverse ++ [.east] ++
          valleyLabels middle.reverse ++ [.west] ++ valleyLabels left.reverse := by
        simp only [original, reverseWord_append, reverseWord_valleyLabels, List.append_assoc]
        rfl
      rw [← solveWordCached_reverseWord, reflected]
      exact accepted

open RayDiagram RayMatching in
/-- A checked two-turn valley whose final endpoint is clear from above
has an anchored match of its first run against the valley floor. -/
theorem left_match_of_clear_valley_finish {pre : List Run} {last : Run} {left middle right : List Ray}
    (checked : check (pre ++ [last]) = true)
    (reads : word (pre ++ [last]) = valleyLabels left ++ [.east] ++ valleyLabels middle ++ [.west] ++ valleyLabels right)
    (nonempty : left ≠ []) (clear : ∀ s ∈ pre, last.height < s.height → s.covers last.finish = false) :
    ∃ v, Arrangable 0 v left.reverse middle := by
  have reads' : word (pre ++ [last]) =
      valleyLabels left ++ .east :: valleyLabels middle ++ .west :: valleyLabels right := by
    simpa only [List.append_assoc, List.singleton_append] using reads
  obtain ⟨a,b,c,runs,east,west,ra,rb,_⟩ := read_two_turn_valley checked reads'
  have ending : last = c := by
    simpa using congrArg List.getLast? runs
  have before : pre = [a,b] := by
    subst last
    exact List.append_cancel_right (show pre ++ [c] = [a,b] ++ [c] from runs)
  subst pre
  subst last
  have neA : a.marks ≠ [] := fun eq => nonempty (ra.symm.trans (eq ▸ rfl))
  rcases three_runs_arranged checked east west neA with leftFits | ⟨lower, covered, _⟩
  · simpa only [ra, rb] using leftFits
  · exact (Bool.false_ne_true ((clear a (by simp) lower).symm.trans covered)).elim

open RayMatching in
/-- The cached solver is sound for two-turn valleys with rays on both
outer runs. The chosen match can lie on either side of the middle run. -/
theorem solveWordCached_sound_of_valley (first : Bool) (left middle right : List Ray)
    (nonemptyLeft : left ≠ []) (nonemptyRight : right ≠ []) :
    let w := valleyLabels left ++ [.east] ++ valleyLabels middle ++ [.west] ++ valleyLabels right
    solveWordCached w = true → FlatFoldable (Assignment.fromJunctions first w.get) := by
  let w := valleyLabels left ++ [.east] ++ valleyLabels middle ++ [.west] ++ valleyLabels right
  change solveWordCached w = true → FlatFoldable (Assignment.fromJunctions first w.get)
  intro accepted
  rcases (solveWordCached_iff_arrangable_valley left middle right nonemptyLeft nonemptyRight).mp accepted with
    ⟨v, leftFits⟩ | ⟨v, rightFits⟩
  · exact flatFoldable_of_valley_arrangable right nonemptyLeft leftFits first
  · have nonempty : right.reverse ≠ [] := by simpa using nonemptyRight
    have alignment : Arrangable 0 v right.reverse.reverse middle.reverse := by
      simpa only [List.reverse_reverse] using rightFits
    have reflected : reverseWord w = valleyLabels right.reverse ++ [.east] ++
        valleyLabels middle.reverse ++ [.west] ++ valleyLabels left.reverse := by
      simp only [w, reverseWord_append, reverseWord_valleyLabels, List.append_assoc]
      rfl
    apply (flatFoldable_iff_reverseWord first w).mpr
    rw [reflected]
    exact flatFoldable_of_valley_arrangable left.reverse nonempty alignment _

open RayMatching in
/-- The unknown trailing balance in an anchored arrangement is
determined by the two ray words. -/
private theorem check_anchored_iff (top bottom : List Ray) :
    RayMatching.check 0 (balance bottom - balance top) top bottom = true ↔
      ∃ tailBalance, Arrangable 0 tailBalance top bottom := by
  rw [RayMatching.check_iff]
  constructor
  · exact fun alignment => ⟨_, alignment⟩
  · rintro ⟨tailBalance, alignment⟩
    have total := alignment.total_balance
    have determined : tailBalance = balance bottom - balance top := by omega
    exact determined ▸ alignment

open RayMatching in
/-- On two-turn valleys with both outer runs nonempty, the cached
search agrees with two anchored greedy matching tests. -/
theorem solveWordCached_eq_greedy_valley (left middle right : List Ray)
    (nonemptyLeft : left ≠ []) (nonemptyRight : right ≠ []) :
    solveWordCached
      (left.map (fun ray => if ray = .north then Junction.north else .south) ++ [.east] ++
        middle.map (fun ray => if ray = .north then Junction.north else .south) ++ [.west] ++
        right.map (fun ray => if ray = .north then Junction.north else .south)) =
      (RayMatching.check 0 (balance middle - balance left) left.reverse middle ||
        RayMatching.check 0 (balance middle - balance right) right middle.reverse) := by
  apply Bool.eq_iff_iff.mpr
  rw [solveWordCached_iff_arrangable_valley left middle right nonemptyLeft nonemptyRight,
    Bool.or_eq_true, ← balance_reverse left, check_anchored_iff]
  rw [← balance_reverse middle, check_anchored_iff]

open RayDiagram RayMatching in
private theorem word_starts_with_run {runs : List Run} {rays : List Ray} {turn : Junction} {tail : List Junction}
    (isTurn : turn.switchWalls = false) (read : word runs = valleyLabels rays ++ turn :: tail) :
    ∃ a b rest, runs = a :: b :: rest ∧ a.marks.map Prod.snd = rays ∧
      (if b.height<a.height then Junction.east else .west) = turn ∧ word (b::rest) = tail := by
  rcases runs with _ | ⟨a, _ | ⟨b,rest⟩⟩
  · have impossible := congrArg List.length read
    simp [word] at impossible
  · have h : turn ∈ word [a] := by rw [read]; exact List.mem_append_right _ List.mem_cons_self
    have ray : turn ∈ valleyLabels (a.marks.map Prod.snd) := by simpa only [word_eq_markLabels, word, List.append_nil, valleyLabels, List.map_map, Function.comp_def] using h
    exact Bool.noConfusion (isTurn.symm.trans (valleyLabels_isRay ray))
  · simp only [word_eq_markLabels a (b::rest), List.append_assoc, List.singleton_append] at read
    have h := ray_prefix_eq (a := if b.height<a.height then .east else .west) (b := turn)
      (by split <;> rfl) isTurn (fun _ => valleyLabels_isRay) (fun _ => valleyLabels_isRay) read
    exact ⟨a, b, rest, rfl, valleyLabels_injective h.1, h.2⟩

open RayDiagram RayMatching in
/-- Read the five runs of a double descent, ascent and final descent. -/
theorem read_double_descent_ascent_descent {runs : List Run} {opening down floor up right : List Ray}
    (checked : check runs = true)
    (read : word runs = valleyLabels opening ++ .east :: (valleyLabels down ++ .east ::
      (valleyLabels floor ++ .west :: (valleyLabels up ++ .east :: valleyLabels right)))) :
    ∃ a b c d e : Run, runs = [a,b,c,d,e] ∧ b.height < a.height ∧ c.height < b.height ∧
      c.height < d.height ∧ e.height < d.height ∧ b.marks.map Prod.snd = down ∧
      c.marks.map Prod.snd = floor ∧ word [b,c,d,e] =
        valleyLabels down ++ .east :: (valleyLabels floor ++ .west :: (valleyLabels up ++ .east :: valleyLabels right)) := by
  obtain ⟨a,b,more,rfl,_,east,readTail⟩ := word_starts_with_run rfl read
  obtain ⟨b',c,more',eq,downRead,east',readBed⟩ := word_starts_with_run rfl readTail
  obtain ⟨rfl,rfl⟩ := List.cons.inj eq
  obtain ⟨c',d,more,eq,floorRead,west,readAscent⟩ := word_starts_with_run rfl readBed
  obtain ⟨rfl,rfl⟩ := List.cons.inj eq
  obtain ⟨d',e,rest,eq,_,east'',readFinal⟩ := word_starts_with_run rfl readAscent
  obtain ⟨rfl,rfl⟩ := List.cons.inj eq
  have count : (word (e :: rest)).countP (fun j => !j.switchWalls) = 0 := by
    rw [readFinal]
    exact List.countP_eq_zero.mpr (fun j mem => by simp [valleyLabels_isRay mem])
  rw [word_turn_count, List.length_cons, Nat.add_sub_cancel] at count
  have empty := List.length_eq_zero_iff.mp count
  subst rest
  have ab : b.height < a.height := by split at east <;> simp_all
  have bc : c.height < b.height := by split at east' <;> simp_all
  have de : e.height < d.height := by split at east'' <;> simp_all
  have cd : c.height < d.height := by
    have diff : c.height ≠ d.height := by
      have uniq := heights_nodup_of_check checked
      simp only [List.map_cons, List.map_nil] at uniq
      exact fun eq => (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp uniq).2).2).1
        (by simp [eq])
    split at west
    · contradiction
    · omega
  exact ⟨a,b,c,d,e,rfl,ab,bc,cd,de,downRead,floorRead,readTail⟩

open RayDiagram RayMatching in
private theorem word_strip_initial_turns {runs : List Run} {leading tail : List Junction}
    (turns : ∀ j ∈ leading, j.switchWalls = false) (read : word runs = leading ++ tail) :
    ∃ pre rest, runs = pre ++ rest ∧ (∀ r ∈ pre, r.marks = []) ∧ word rest = tail := by
  induction leading generalizing runs with
  | nil => exact ⟨[],runs,rfl,by simp,read⟩
  | cons turn more ih =>
    have kind := turns turn List.mem_cons_self
    change word runs = valleyLabels [] ++ turn :: (more ++ tail) at read
    obtain ⟨a,b,rs,rfl,empty,_,later⟩ := word_starts_with_run kind read
    obtain ⟨pre, rest, eq, unmarked, body⟩ := ih
      (fun j mem => turns j (List.mem_cons_of_mem _ mem)) later
    exact ⟨a::pre, rest, congrArg (List.cons a) eq, fun r rm =>
      (List.mem_cons.mp rm).elim (fun same => same.symm ▸ List.map_eq_nil_iff.mp empty) (unmarked r), body⟩

open RayDiagram RayMatching in
private theorem unmarked_of_word_only_turns {runs : List Run}
    (turns : ∀ j ∈ word runs, j.switchWalls = false) : ∀ r ∈ runs, r.marks = [] := by
  induction runs with
  | nil => simp
  | cons a rs ih =>
    intro r rm
    rcases List.mem_cons.mp rm with rfl | mem
    · by_contra nonempty
      obtain ⟨p, ps, haveMarks⟩ := List.exists_cons_of_ne_nil nonempty
      let label := if p.2 = .north then Junction.north else .south
      have marker : label ∈ valleyLabels (r.marks.map Prod.snd) := by
        rw [haveMarks]
        exact List.mem_cons_self
      have inWord : label ∈ word (r::rs) := by
        rw [word_eq_markLabels]
        exact List.mem_append_left _ (List.mem_append_left _ marker)
      exact Bool.noConfusion ((turns _ inWord).symm.trans (valleyLabels_isRay marker))
    · exact ih (fun j inWord => turns j (by rw [word_eq_markLabels]; exact List.mem_append_right _ inWord)) r mem

open RayDiagram RayMatching in
/-- A valley with only terminal turns outside it is read from three
consecutive runs, with all other runs unmarked. -/
theorem read_valley_between_terminal_turns {runs : List Run} {leading trailing : List Junction}
    {left middle right : List Ray} (checked : check runs = true)
    (leadingTurns : ∀ j ∈ leading, j.switchWalls = false)
    (trailingTurns : ∀ j ∈ trailing, j.switchWalls = false)
    (read : word runs = leading ++ (valleyLabels left ++ .east :: (valleyLabels middle ++ .west ::
      (valleyLabels right ++ trailing)))) :
    ∃ (pre : List Run) (a b c : Run) (post : List Run), runs = pre ++ a :: b :: c :: post ∧
      (∀ r ∈ pre ++ post, r.marks = []) ∧ b.height < a.height ∧ b.height < c.height ∧
      a.marks.map Prod.snd = left ∧ b.marks.map Prod.snd = middle ∧ c.marks.map Prod.snd = right := by
  obtain ⟨pre, body, shape, noFront, readBody⟩ := word_strip_initial_turns leadingTurns read
  obtain ⟨a, b, tail, rfl, labelsA, descends, readTail⟩ := word_starts_with_run (turn := .east) rfl readBody
  obtain ⟨b', c, post, same, labelsB, ascends, readPost⟩ := word_starts_with_run (turn := .west) rfl readTail
  obtain ⟨eq, rfl⟩ := List.cons.inj same
  subst b'
  have heights := heights_nodup_of_check checked
  have bh : b.height < a.height := by split at descends <;> simp_all
  have cb : b.height < c.height := by
    have diff : b.height ≠ c.height := by
      rw [shape, List.map_append, List.nodup_append] at heights
      have distinct := (List.nodup_cons.mp (List.nodup_cons.mp heights.2.1).2).1
      exact fun eq => distinct (by simp [eq])
    split at ascends
    · cases ascends
    · omega
  have markedTail : c.marks.map Prod.snd = right ∧ (∀ r ∈ post, r.marks = []) := by
    cases trailing with
    | nil =>
      simp only [List.append_nil] at readPost
      have count : (word (c::post)).countP (fun j => !j.switchWalls) = 0 := by
        rw [readPost]
        exact List.countP_eq_zero.mpr (fun j mem => by simp [valleyLabels_isRay mem])
      rw [word_turn_count, List.length_cons, Nat.add_sub_cancel] at count
      have empty := List.length_eq_zero_iff.mp count
      subst post
      exact ⟨valleyLabels_injective (by simpa only [word_eq_markLabels, List.append_nil, word, valleyLabels, List.map_map, Function.comp_def] using readPost), by simp⟩
    | cons next remaining =>
      obtain ⟨c', d, rest, same, labels, _, later⟩ :=
        word_starts_with_run (trailingTurns next List.mem_cons_self) readPost
      obtain ⟨eq, rfl⟩ := List.cons.inj same
      subst c'
      have noRear := unmarked_of_word_only_turns (runs := d::rest) (fun j mem =>
        trailingTurns j (List.mem_cons_of_mem _ (later ▸ mem)))
      exact ⟨labels, noRear⟩
  exact ⟨pre, a, b, c, post, shape, fun r mem => (List.mem_append.mp mem).elim
    (noFront r) (markedTail.2 r), bh, cb, labelsA, labelsB, markedTail.1⟩

open RayDiagram RayMatching in
private theorem word_turn_after_leading {runs : List Run} {leading tail : List Junction}
    {rays : List Ray} {turn : Junction} (isTurn : turn.switchWalls = false)
    (read : word runs = leading ++ (valleyLabels rays ++ turn :: tail)) :
    ∃ pre a b rest, runs = pre ++ a :: b :: rest ∧
      rays <:+ a.marks.map Prod.snd ∧
      (if b.height < a.height then Junction.east else .west) = turn ∧ word (b :: rest) = tail := by
  have memTurn : turn ∈ word runs := by
    rw [read]
    exact List.mem_append_right _ (List.mem_append_right _ List.mem_cons_self)
  induction runs generalizing leading with
  | nil => simp [word] at memTurn
  | cons a rs ih =>
    cases rs with
    | nil =>
      have ray : turn ∈ valleyLabels (a.marks.map Prod.snd) := by
        simpa only [word_eq_markLabels, word, List.append_nil, valleyLabels, List.map_map, Function.comp_def] using memTurn
      exact Bool.noConfusion (isTurn.symm.trans (valleyLabels_isRay ray))
    | cons b rest =>
      let labels := valleyLabels (a.marks.map Prod.snd)
      let connector := if b.height < a.height then Junction.east else .west
      change word (a :: b :: rest) = _ at read
      have shape : labels ++ connector :: word (b :: rest) = leading ++ (valleyLabels rays ++ turn :: tail) := by
        simpa only [word_eq_markLabels a, List.append_assoc, List.singleton_append] using read
      by_cases longer : labels.length < leading.length
      · have shifted := congrArg (List.drop (labels.length + 1)) shape
        rw [List.drop_append_of_le_length (by omega : labels.length + 1 ≤ leading.length)] at shifted
        rw [List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append,
          show labels.length + 1 - labels.length = 1 by omega] at shifted
        change word (b :: rest) = _ at shifted
        have mem : turn ∈ word (b :: rest) := by
          rw [shifted]
          exact List.mem_append_right _ (List.mem_append_right _ List.mem_cons_self)
        obtain ⟨pre, u, v, rest', split, suffix, readTurn, more⟩ := ih shifted mem
        exact ⟨a :: pre, u, v, rest', congrArg (List.cons a) split, suffix, readTurn, more⟩
      · have shifted := congrArg (List.drop leading.length) shape
        rw [List.drop_append_of_le_length (by omega : leading.length ≤ labels.length), List.drop_left] at shifted
        have before := ray_prefix_eq (a := connector) (b := turn)
          (by dsimp [connector]; split <;> rfl) isTurn
          (fun _ mem => valleyLabels_isRay (List.mem_of_mem_drop mem))
          (fun _ => valleyLabels_isRay) shifted
        have dropLabels : (a.marks.map Prod.snd).drop leading.length = rays := by
          apply valleyLabels_injective
          simpa only [labels, valleyLabels, List.map_drop] using before.1
        have suffix : rays <:+ a.marks.map Prod.snd :=
          ⟨(a.marks.map Prod.snd).take leading.length, by rw [← dropLabels, List.take_append_drop]⟩
        exact ⟨[], a, b, rest, rfl, suffix, before.2⟩

open RayDiagram RayMatching in
private theorem word_ray_prefix {c : Run} {post : List Run} {rays : List Ray} {tail : List Junction}
    (read : word (c :: post) = valleyLabels rays ++ tail) : rays <+: c.marks.map Prod.snd := by
  let onlyRays := List.takeWhile Junction.switchWalls
  have keeps (a : List Ray) : (valleyLabels a).takeWhile Junction.switchWalls = valleyLabels a :=
    List.takeWhile_eq_self_iff.mpr (fun _ => valleyLabels_isRay)
  have head : onlyRays (word (c :: post)) = valleyLabels (c.marks.map Prod.snd) := by
    change List.takeWhile _ _ = _
    rw [word_eq_markLabels, List.append_assoc, List.takeWhile_append, keeps, ite_eq_left rfl]
    cases post with
    | nil => simp [word]
    | cons d rest =>
      change _ ++ ((if d.height < c.height then .east else .west) :: word (d :: rest)).takeWhile Junction.switchWalls = _
      rw [List.takeWhile_cons, show (if d.height < c.height then Junction.east else .west).switchWalls = false by split <;> rfl]
      simp
  have front : valleyLabels rays <+: valleyLabels (c.marks.map Prod.snd) := by
    refine ⟨onlyRays tail, ?_⟩
    rw [← head, read]
    simp only [onlyRays, List.takeWhile_append, keeps, ↓reduceIte]
  rw [List.prefix_iff_eq_take] at front ⊢
  apply valleyLabels_injective
  simpa only [valleyLabels, List.length_map, List.map_take] using front

open RayDiagram RayMatching in
/-- A ray-bounded valley factor starts in a suffix of one run and ends
in a prefix of the third. Its middle run lies below both outer runs. -/
theorem read_valley_factor {runs : List Run} {leading trailing : List Junction}
    {left middle right : List Ray} (checked : check runs = true)
    (read : word runs = leading ++ (valleyLabels left ++ .east :: (valleyLabels middle ++ .west ::
      (valleyLabels right ++ trailing)))) :
    ∃ (pre : List Run) (a b c : Run) (post : List Run), runs = pre ++ a :: b :: c :: post ∧
      b.height < a.height ∧ b.height < c.height ∧ left <:+ a.marks.map Prod.snd ∧
      b.marks.map Prod.snd = middle ∧ right <+: c.marks.map Prod.snd := by
  obtain ⟨pre, a, b, rest, shape, labelsA, descends, readTail⟩ := word_turn_after_leading (turn := .east) rfl read
  obtain ⟨b', c, post, same, labelsB, ascends, readPost⟩ := word_starts_with_run (turn := .west) rfl readTail
  obtain ⟨eq, rfl⟩ := List.cons.inj same
  subst b'
  have heights := heights_nodup_of_check checked
  have bh : b.height < a.height := by split at descends <;> simp_all
  have cb : b.height < c.height := by
    have diff : b.height ≠ c.height := by
      rw [shape, List.map_append, List.nodup_append] at heights
      have distinct := (List.nodup_cons.mp (List.nodup_cons.mp heights.2.1).2).1
      exact fun eq => distinct (by simp [eq])
    split at ascends
    · cases ascends
    · omega
  exact ⟨pre, a, b, c, post, shape, bh, cb, labelsA, labelsB, word_ray_prefix readPost⟩

end MapFolding.GluingCandidate
