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

end MapFolding.GluingCandidate
