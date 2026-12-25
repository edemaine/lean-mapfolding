import MapFolding.ValleyLeftChain

/-! Assemble a static stack from the positioned two-turn valley drawing.
The final run is above the prefix and extends past its right edge. -/

namespace MapFolding.GluingCandidate

open RayDiagram RayDiagram.Segment RayMatching ComponentAssembly RayFaceAccounting

private theorem positioned_valley_nested {runs : List Run} (valid : check runs = true)
    {p : Mark} {rest bottom : List Mark} {y : Nat}
    (sub : (p :: rest).Sublist bottom) (positive : 0 < p.1) (before : p.1 < y)
    {s t : Segment runs}
    (first : s.run = ⟨p.1-1, y, 1, p :: rest⟩)
    (second : t.run = ⟨y, 0, 0, bottom.reverse⟩)
    (overlap : s.Overlaps t) :
    (s.left ≤ t.left ∧ t.right ≤ s.right) ∨ (t.left ≤ s.left ∧ s.right ≤ t.right) := by
  have sorted (q : Run) (mem : q ∈ runs) : q.wellOrdered = true :=
    List.all_eq_true.mp (ordered_of_check valid) q mem
  have sOrdered := sorted s.run s.runMem
  have tOrdered := sorted t.run t.runMem
  obtain ⟨leftS, rightS⟩ := s.run.segment_endpoints_mem s.segmentMem
  have pAtA : p.1 ∈ s.run.points := by
    rw [first]
    simp [Run.points]
  have transfer (n : Nat) (mem : n ∈ s.run.points) : n = p.1-1 ∨ n ∈ t.run.points := by
    rw [first, Run.points] at mem
    rw [second, Run.points]
    rcases List.mem_cons.mp mem with rfl | restMem
    · exact Or.inl rfl
    · rcases List.mem_append.mp restMem with xMark | atEnd
      · obtain ⟨m, hm, rfl⟩ := List.mem_map.mp xMark
        exact Or.inr (List.mem_cons_of_mem _ (List.mem_append_left _ <|
          List.mem_map_of_mem (List.mem_reverse.mpr (sub.subset hm))))
      · exact Or.inr ((List.mem_singleton.mp atEnd).symm ▸ List.mem_cons_self)
  have bounded : p.1-1 ≤ s.left := by
    have atStart : s.run.left = p.1-1 := by
      rw [first]
      exact Nat.min_eq_left (by dsimp; omega)
    exact atStart ▸ (s.bounds valid).1
  have noRight : ¬ (t.left < s.right ∧ s.right < t.right) := by
    rcases transfer _ rightS with init | hm
    · exact ((s.nonempty valid).not_ge (init.symm ▸ bounded)).elim
    · exact t.run.no_point_inside_segment tOrdered t.segmentMem hm
  rcases transfer _ leftS with init | hm
  · have width := s.nonempty valid
    have firstWidth : s.right ≤ p.1 := by
      by_contra! beyond
      exact s.run.no_point_inside_segment sOrdered s.segmentMem pAtA ⟨by omega, beyond⟩
    unfold Segment.Overlaps at overlap
    omega
  · have noLeft := t.run.no_point_inside_segment tOrdered t.segmentMem hm
    unfold Segment.Overlaps at overlap
    omega

end MapFolding.GluingCandidate

namespace MapFolding.GluingCandidate

open RayDiagram RayDiagram.Segment RayMatching ComponentAssembly RayFaceAccounting RayStationStack

/-- The positioned valley gives a flat fold when the lower two runs
share the upper run's marks and the last run extends beyond both. -/
theorem exists_layout_of_positioned_valley_with_capped_east (first : Bool)
    (p : Mark) (rest bottom extra : List Mark) (y finish : Nat)
    (sub : (p :: rest).Sublist bottom)
    (bounds : ∀ m ∈ bottom, 3 ≤ m.1 ∧ m.1 < y ∧ m.1 % 3 = 0)
    (bottomFirst : ∃ m ∈ bottom, m.1 = 3)
    (far : ∀ m ∈ extra, y < m.1) (endFar : y < finish)
    (valid : check [⟨p.1-1,y,1,p :: rest⟩, ⟨y,0,0,bottom.reverse⟩, ⟨0,finish,2,extra⟩] = true) :
    let w := word [⟨p.1-1,y,1,p :: rest⟩, ⟨y,0,0,bottom.reverse⟩, ⟨0,finish,2,extra⟩]
    (∃ layout : TunnelWallOrder first w.get, extra = [] → ∀ q : Gap w, q ≠ Fin.last w.length →
      InsideTunnel (wallInterval layout.wallRank q) (wallInterval layout.wallRank (Fin.last w.length))) ∧
    (extra = [] → ∃ layout : TunnelWallOrder first (Fin.cases .east w.get), layout.InitialWallsSameRegion ∧
      ∀ q ≠ Fin.last (w.length+1), InsideTunnel (wallInterval layout.wallRank q)
        (wallInterval layout.wallRank (Fin.last (w.length+1)))) := by
  let a : Run := ⟨p.1-1,y,1,p :: rest⟩
  let b : Run := ⟨y,0,0,bottom.reverse⟩
  let c : Run := ⟨0,finish,2,extra⟩
  let pre := [a,b]
  let full := pre ++ [c]
  let w := word full
  change (∃ layout : TunnelWallOrder first w.get, extra = [] → ∀ q : Gap w, q ≠ Fin.last w.length →
      InsideTunnel (wallInterval layout.wallRank q) (wallInterval layout.wallRank (Fin.last w.length))) ∧
    (extra = [] → ∃ layout : TunnelWallOrder first (Fin.cases .east w.get), layout.InitialWallsSameRegion ∧
      ∀ q ≠ Fin.last (w.length+1), InsideTunnel (wallInterval layout.wallRank q)
        (wallInterval layout.wallRank (Fin.last (w.length+1))))
  change check full = true at valid
  obtain ⟨x, h, order, injective, stations, drawn⟩ := exists_indexed_drawing_of_check valid
  change drawWord x h = full at drawn
  have checked : check (drawWord x h) = true := drawn.symm ▸ valid
  let seg := gapSegment order injective
  let raw (q : Gap w) := Segment.ofColumn valid q
  have transport {w : List Junction} {rs : List Run} {xs : WordPoint w → Nat} {hs : RunIndex w → Nat}
      (ord : WordDrawingOrder xs hs) (inj : Function.Injective hs) (eq : drawWord xs hs = rs)
      (valid : check rs = true) (q : Gap w) :
      cast (congrArg Segment eq) (gapSegment ord inj q) =
        Segment.ofColumn valid
          (q.cast (congrArg (·.length + 1) ((word_drawWord_of_order ord).symm.trans (congrArg word eq)))) := by
    subst rs
    exact gapSegment_eq_ofColumn ord inj valid q
  have carry (q : Gap w) : cast (congrArg Segment drawn) (seg q) = raw q := by
    rw [transport order injective drawn valid q]
    congr 1
  have unchanged {rs ts : List Run} (eq : rs = ts) (s : Segment rs) :
      let t := cast (congrArg Segment eq) s
      t.run = s.run ∧ t.left = s.left ∧ t.right = s.right ∧
        t.traversalEndpoints = s.traversalEndpoints := by cases eq; exact ⟨rfl,rfl,rfl,rfl⟩
  have read (q : Gap w) :
      (raw q).height = h (gapRun w q) ∧ (raw q).left = x (gapLeft w q) ∧
        (raw q).right = x (gapRight w q) ∧ (raw q).run = (seg q).run ∧
        (raw q).traversalEndpoints = (x q.castSucc, x q.succ) := by
    have same := unchanged drawn (seg q)
    dsimp only at same
    rw [carry q] at same
    exact ⟨(congrArg Run.height same.1).trans (gapSegment_height order injective q),
      same.2.1, same.2.2.1, same.1, same.2.2.2.trans (gapSegment_traversalEndpoints order injective checked q)⟩
  have maxLast (s : Segment full) (run : s.run = c) : s.IsTop := by
    intro t owns
    have bounded : t.height ≤ 2 := by
      have cases : t.run = a ∨ t.run = b ∨ t.run = c := by
        have mem := t.runMem
        simpa [full, pre] using mem
      rcases cases with eq | eq | eq <;> simp [Segment.height, eq, a, b, c]
    have atC : s.height = 2 := congrArg Run.height run
    exact owns.eq_of_height_eq valid (le_antisymm owns.height_le (atC.symm ▸ bounded))
  have preValid : check pre = true := check_prefix_of_maximal_final_run valid (by simp [pre]) maxLast
  have length : (word pre).length + 1 ≤ w.length := by simp [w, full, pre, word, a, b, c]
  let g : Gap w := ⟨(word pre).length+1, by omega⟩
  have firstData := Segment.ofColumn_first_of_final_run (pre := pre) (r := c)
    (by simp [pre]) valid g rfl
  have gRun : (raw g).run = c := firstData.1
  have gHeight : h (gapRun w g) = 2 := (read g).1.symm.trans (congrArg Run.height gRun)
  have cForward : c.forward = true := by simpa [c, Run.forward] using Nat.zero_lt_of_lt endFar
  have gLeft : x (gapLeft w g) = 0 := by
    exact (read g).2.1.symm.trans (by
      have endpoints := firstData.2
      change (raw g).traversalEndpoints = _ at endpoints
      simp only [Segment.traversalEndpoints, gRun, cForward, ↓reduceIte] at endpoints
      exact congrArg Prod.fst endpoints)
  have gRight : y < x (gapRight w g) := by
    have endpoints := firstData.2
    change (raw g).traversalEndpoints = _ at endpoints
    simp only [Segment.traversalEndpoints, gRun, cForward, ↓reduceIte] at endpoints
    have hi : (raw g).right = (c.marks.head?.map Prod.fst).getD c.finish :=
      congrArg Prod.snd endpoints
    rw [← (read g).2.2.1, hi]
    cases extra with
    | nil => exact endFar
    | cons m rest => exact far m List.mem_cons_self
  have direction : goingRight w g.val = true := by
    have ep := (read g).2.2.2.2
    simp only [Segment.traversalEndpoints, gRun, cForward, ↓reduceIte] at ep
    cases dir : goingRight w g.val
    · have startAt : (raw g).left = x g.castSucc := congrArg Prod.fst ep
      have finishAt : (raw g).right = x g.succ := congrArg Prod.snd ep
      have width := (raw g).nonempty valid
      have wrongL := (read g).2.1
      have wrongR := (read g).2.2.1
      simp [gapLeft, gapRight, dir] at wrongL wrongR
      omega
    · rfl
  have earlier (q : Gap w) (before : q.val < g.val) : (raw q).run = a ∨ (raw q).run = b := by
    let z : Gap (word pre) := ⟨q.val, before⟩
    have old := Segment.ofColumn_ofPrefix preValid valid z q rfl
    have mem : (raw q).run ∈ pre := congrArg Segment.run old ▸ (Segment.ofColumn preValid z).runMem
    simpa [pre] using mem
  have afterRun (q : Gap w) (after : g.val < q.val) : (raw q).run = c := by
    rcases List.mem_append.mp (raw q).runMem with earlier | last
    · have tooEarly := Segment.column_index_le_of_run_mem_prefix preValid valid
        (Nat.le_of_succ_le length) q earlier
      dsimp [g] at after
      omega
    · exact List.mem_singleton.mp last
  have prior (q : Gap w) (before : q.val < g.val) :
      h (gapRun w q) < h (gapRun w g) ∧ x (gapRight w q) ≤ y := by
    have bound := ((raw q).bounds valid).2
    rw [← (read q).1, ← (read q).2.2.1, gHeight]
    have pBound := bounds p (sub.subset List.mem_cons_self)
    rcases earlier q before with eq | eq
    · rw [eq] at bound
      exact ⟨by simp [Segment.height, eq, a],
        bound.trans_eq (max_eq_right (by dsimp [a]; omega) : a.right = y)⟩
    · rw [eq] at bound
      exact ⟨by simp [Segment.height, eq, b], bound.trans_eq (max_eq_left (Nat.zero_le y))⟩
  have later (q : Gap w) (after : g.val < q.val) :
      gapRun w q = gapRun w g ∧ x (gapRight w g) ≤ x (gapLeft w q) := by
    have same : (raw q).run = (raw g).run := (afterRun q after).trans gRun.symm
    have level := congrArg Run.height same
    change (raw q).height = (raw g).height at level
    refine ⟨injective ((read q).1.symm.trans (level.trans (read g).1)), ?_⟩
    have different :
        ((raw q).left, (raw q).right) ≠ ((raw g).left, (raw g).right) := by
      intro eq
      have ep : (raw q).traversalEndpoints = (raw g).traversalEndpoints := by
        simp only [Segment.traversalEndpoints, same, (Prod.mk.inj eq).1, (Prod.mk.inj eq).2]
      have equal := Segment.eq_of_traversalData (RunConditions.of_check valid) level ep
      exact after.ne (congrArg Fin.val (Segment.ofColumn_injective valid equal)).symm
    have separate := (raw q).run.segments_separated
      (List.all_eq_true.mp (ordered_of_check valid) _ (raw q).runMem)
      (raw q).segmentMem (same.symm ▸ (raw g).segmentMem) different
    have width := (raw q).nonempty valid
    rw [(read q).2.1, (read q).2.2.1, (read g).2.1, (read g).2.2.1] at separate
    rcases separate with early | late
    · rw [gLeft] at early
      exact (Nat.not_lt_zero _ (width.trans_le ((read q).2.2.1.trans_le early))).elim
    · exact late
  have nested (q t : Gap w) (qBefore : q.val < g.val) (tBefore : t.val < g.val) (ov : GapOverlap x q t) :
      (x (gapLeft w q) ≤ x (gapLeft w t) ∧ x (gapRight w t) ≤ x (gapRight w q)) ∨
        (x (gapLeft w t) ≤ x (gapLeft w q) ∧ x (gapRight w q) ≤ x (gapRight w t)) := by
    have overlap : (raw q).Overlaps (raw t) := by
      unfold Segment.Overlaps
      rw [(read q).2.1, (read q).2.2.1, (read t).2.1, (read t).2.2.1]
      exact ov
    have sameRun (same : (raw q).run = (raw t).run) :
        ((raw q).left ≤ (raw t).left ∧ (raw t).right ≤ (raw q).right) := by
      have level : (raw q).height = (raw t).height := congrArg Run.height same
      have connected := Within.of_overlap level.le overlap
      rw [connected.eq_of_height_eq valid level]
      exact ⟨le_rfl, le_rfl⟩
    rw [← (read q).2.1, ← (read q).2.2.1, ← (read t).2.1, ← (read t).2.2.1]
    have pBound := bounds p (sub.subset List.mem_cons_self)
    rcases earlier q qBefore with qa | qb <;> rcases earlier t tBefore with ta | tb
    · exact Or.inl (sameRun (qa.trans ta.symm))
    · exact positioned_valley_nested valid sub (by omega) pBound.2.1 qa tb overlap
    · exact (positioned_valley_nested valid sub (by omega) pBound.2.1 ta qb overlap.symm).symm
    · exact Or.inl (sameRun (qb.trans tb.symm))
  have part₀ : 3 < y := by
    obtain ⟨m, mem, eq⟩ := bottomFirst
    exact eq ▸ (bounds m mem).2.1
  have firstVisible : ∃ j : Fin w.length, VisibleToGap x h j g ∧ x (markerPoint j) = 3 := by
    have origin {r : Run} (mem : r ∈ full) {m : Mark} (marked : m ∈ r.marks)
        (atX : m.1 = 3) (low : r.height < 2)
        (clear : ∀ t ∈ full, r.height < t.height → t.height < 2 → 3 < t.left) :
        ∃ j : Fin w.length, VisibleToGap x h j g ∧ x (markerPoint j) = 3 := by
      obtain ⟨j, label, ray, level, found⟩ := drawWord_mark_origin_of_order order (drawn.symm ▸ mem) marked
      have point : x (markerPoint j) = 3 := (congrArg Prod.fst found).symm.trans atX
      refine ⟨j, ⟨(switchWalls_eq_isRay j).trans (by simp [ray]), ?_, ?_, ?_⟩, point⟩
      · unfold InGap
        rw [point, gLeft]
        exact ⟨by decide, part₀.trans gRight⟩
      · rw [← level, gHeight]
        exact low
      · rintro ⟨k, kh₁, kh₂, cover, _⟩
        obtain ⟨t, tm, th, tl, _⟩ := drawWord_run_of_gap_of_order order.gaps injective k
        have outside := clear t (drawn ▸ tm)
          ((level.trans_lt kh₁).trans_eq th.symm) (th.trans_lt (kh₂.trans_eq gHeight))
        exact outside.not_ge ((tl.trans_le cover).trans_eq point)
    have pBound := bounds p (sub.subset List.mem_cons_self)
    by_cases firstAt : p.1 = 3
    · exact origin (r := a) (m := p) (by simp [full,pre]) (by simp [a]) firstAt (by change 1 < 2; decide)
        (fun t _ lo hi => (by change 1 < t.height at lo; omega : False).elim)
    · obtain ⟨m, mem, atX⟩ := bottomFirst
      apply origin (r := b) (m := m) (by simp [full,pre]) (List.mem_reverse.mpr mem) atX (by change 0 < 2; decide)
      intro t tm lo hi
      have cases : t = a ∨ t = b ∨ t = c := by simpa [full,pre] using tm
      rcases cases with rfl | rfl | rfl
      · change 3 < min (p.1 - 1) y
        exact lt_min (by omega) part₀
      · exact (lt_irrefl _ lo).elim
      · exact ((show c.height = 2 from rfl) ▸ hi).false.elim
  obtain ⟨j₀, seen, x₀⟩ := firstVisible
  let turn : Fin w.length := ⟨(word pre).length, by omega⟩
  have wordRead : w = word pre ++ [.west] ++ extra.map (fun m => if m.2 = .north then .north else .south) := by
    simp [w, full, pre, word, a,b,c, List.append_assoc]
  have turnRead : w[turn.val]? = some .west := by
    change w[(word pre).length]? = some .west
    rw [wordRead, List.append_assoc, List.getElem?_append_right le_rfl, Nat.sub_self]
    rfl
  have turnPoint : markerPoint turn = g.castSucc := rfl
  have atZero : x (markerPoint turn) = 0 := by
    rw [turnPoint]
    simpa only [gapLeft, direction, ↓reduceIte] using gLeft
  have stationAtTurn : IsStation w (markerPoint turn) := by
    refine Or.inr (Or.inr (Or.inr ?_))
    simpa only [markerPoint, Fin.val_castSucc, Fin.val_succ, Nat.add_sub_cancel] using turnRead
  have firstPoint : x 0 = p.1-1 := by
    have st := congrArg List.head? (drawWord_stations x h)
    rw [drawn] at st
    simpa [full, pre, a,b,c, stationAbscissas, stationIndices] using st.symm
  have junctions (j : Fin w.length) (early : j.val + 1 < g.val) :
      x (markerPoint j₀) < x (markerPoint j) ∨
      (x (markerPoint j₀) = x (markerPoint j) ∧ (w.get j).switchWalls = true) := by
    rw [x₀]
    cases ray : toRay w[j.val] with
    | some label =>
      obtain ⟨r, rm, height, mark⟩ := drawWord_mark_of_order order ray
      have same := drawWord_run_eq_of_height injective rm (seg j.castSucc).runMem
        (height.trans (gapSegment_height order injective j.castSucc).symm)
      have markOnRun : (x (markerPoint j), label) ∈ (raw j.castSucc).run.marks :=
        (same.trans (read j.castSucc).2.2.2.1.symm) ▸ mark
      have coord : 3 ≤ x (markerPoint j) := by
        have before : j.castSucc.val < g.val := by
          change j.val < g.val
          omega
        rcases earlier j.castSucc before with eq | eq
        · rw [eq] at markOnRun
          exact (bounds _ (sub.subset markOnRun)).1
        · rw [eq] at markOnRun
          exact (bounds _ (List.mem_reverse.mp markOnRun)).1
      exact (lt_or_eq_of_le coord).imp id
        (fun eq => ⟨eq, (switchWalls_eq_isRay j).trans (by simp [ray])⟩)
    | none =>
      have isStation : IsStation w (markerPoint j) := by
        have index : (markerPoint j).val - 1 = j.val := by simp [markerPoint]
        rw [IsStation, index, List.getElem?_eq_getElem j.isLt]
        cases kind : w[j.val] <;> simp [kind, toRay] at ray ⊢
      have stationList := (drawWord_stations x h).symm.trans (congrArg stationAbscissas drawn)
      have atStation : x (markerPoint j) ∈ stationAbscissas full :=
        stationList ▸ List.mem_map_of_mem (mem_stationIndices_iff.mpr isStation)
      have cases : x (markerPoint j) = p.1-1 ∨ x (markerPoint j) = y ∨
          x (markerPoint j) = 0 ∨ x (markerPoint j) = finish := by
        simpa [full, pre, a,b,c, stationAbscissas] using atStation
      rcases cases with initial | east | west | final
      · have points := stations (Or.inl rfl) (firstPoint.trans initial.symm)
        exact (by have eq := congrArg Fin.val points; change 0 = j.val + 1 at eq; omega : False).elim
      · exact Or.inl (east ▸ part₀)
      · have eq := markerPoint_injective (stations stationAtTurn (atZero.trans west.symm))
        have idx : turn.val = j.val := congrArg Fin.val eq
        change (word pre).length = j.val at idx
        exact (by dsimp [g] at early; omega : False).elim
      · exact Or.inl (final ▸ part₀.trans endFar)
  have prefixOrders : CheckedComponentOrders (word pre) := by
    apply checkedComponentOrders_of_at_most_one_turn
    let labels (marks : List Mark) := marks.map (fun m => if m.2 = .north then Junction.north else .south)
    have zero (marks : List Mark) :
        (labels marks).countP (fun j => decide (j = Junction.east ∨ j = Junction.west)) = 0 := by
      induction marks with
      | nil => rfl
      | cons m ms ih =>
        change (List.cons _ (labels ms)).countP _ = 0
        rw [List.countP_cons, ih]
        cases ray : m.2 <;> simp [ray]
    have wordPre : word pre = labels a.marks ++ [.east] ++ labels b.marks := by
      simp [pre, labels, word, a,b, List.append_assoc]
    rw [runNumber, List.take_length, wordPre, List.countP_append, List.countP_append, zero, zero]
    decide
  obtain ⟨layout,encloses,addEast⟩ := ComponentAssembly.exists_layout_of_left_chain_final_run first
    order injective stations checked drawn (by simp [pre]) prefixOrders maxLast
    ((read g).2.2.2.1.symm.trans gRun) rfl direction gLeft gRight prior later nested seen junctions
  have endAt (empty : extra = []) : g = Fin.last w.length := by
    apply Fin.ext
    change (word pre).length + 1 = w.length
    simp [wordRead, empty]
  refine ⟨⟨layout,?_⟩,?_⟩
  · intro empty q ne
    rw [← endAt empty]
    have earlier : q.val < (Fin.last w.length).val :=
      lt_of_le_of_ne (Fin.le_last q) (Fin.val_injective.ne ne)
    exact encloses q ((endAt empty).symm ▸ earlier)
  · intro empty
    have zeroBefore : (0 : Gap w) < g := by change 0 < (word pre).length+1; omega
    have initialRun : (raw 0).run = a := by
      rcases earlier 0 zeroBefore with yes | no
      · exact yes
      · have side : gapLeft w (0 : Gap w) = 0 := by
          simp [gapLeft,goingRight]
        have coord : (raw 0).left = p.1-1 := by rw [(read 0).2.1,side,firstPoint]
        have leftMem := ((raw 0).run.segment_endpoints_mem (raw 0).segmentMem).1
        rw [no,coord] at leftMem
        have point : p.1-1 = y ∨ p.1-1 = 0 ∨ (p.1-1) ∈ bottom.map Prod.fst := by
          simpa [b,Run.points,List.mem_reverse,List.mem_map,or_assoc,or_comm,or_left_comm] using leftMem
        have pValid := bounds p (sub.subset List.mem_cons_self)
        rcases point with early | empty | other
        · omega
        · omega
        · obtain ⟨m,mem,eq⟩ := List.mem_map.mp other
          have mValid := bounds m mem
          omega
    have initialHeight : h (gapRun w (0 : Gap w)) = 1 :=
      (read 0).1.symm.trans (congrArg Run.height initialRun)
    let begin : Fin w.length := ⟨0,by have := turn.isLt; omega⟩
    have startAt : begin.castSucc = 0 := rfl
    have label : toRay w[begin.val] = some p.2 := by
      cases tone : p.2 <;> simp [begin,w,full,pre,word,a,toRay,tone]
    have beginRay : (w.get begin).switchWalls = true :=
      (switchWalls_eq_isRay begin).trans (by simp [label])
    obtain ⟨u,um,level,mark⟩ := drawWord_mark_of_order order label
    have higher : u.height = 1 := level.trans initialHeight
    have uEq : u = a := by
      have member : u ∈ full := drawn ▸ um
      have cases : u = a ∨ u = b ∨ u = c := by simpa [full,pre] using member
      rcases cases with eq | rfl | rfl
      · exact eq
      · cases higher
      · cases higher
    have loc : InGap x (markerPoint begin) g := by
      have sorted := List.all_eq_true.mp (ordered_of_check checked) u um
      have inside := u.mark_inside sorted mark
      have lo : 0 ≤ u.left := Nat.zero_le _
      have hi : u.right ≤ y := by
        have pValid := bounds p (sub.subset List.mem_cons_self)
        simpa [uEq,a,Run.right] using (show max (p.1-1) y ≤ y from max_le (by omega) le_rfl)
      unfold InGap
      rw [gLeft]
      exact ⟨lo.trans_lt inside.1, inside.2.trans_le hi |>.trans gRight⟩
    have startVisible : VisibleToGap x h begin g := by
      refine ⟨beginRay,loc,by rw [startAt,initialHeight,gHeight]; decide,?_⟩
      rintro ⟨k,lo,hi,_,_⟩
      rw [startAt,initialHeight] at lo
      rw [gHeight] at hi
      omega
    have maxInitial (q : Gap w) (ne : q ≠ g) : h (gapRun w q) ≤ h (gapRun w 0) := by
      have early : q < g := endAt empty ▸ lt_of_le_of_ne (Fin.le_last q) (fun eq => ne (eq.trans (endAt empty).symm))
      rw [initialHeight,← (read q).1]
      rcases earlier q early with eq | eq <;> simp [Segment.height,eq,a,b]
    have west : w.get turn = .west := Option.some.inj
      ((List.getElem?_eq_getElem turn.isLt).symm.trans turnRead)
    exact addEast (endAt empty) turn begin (Fin.ext rfl) west startAt startVisible maxInitial

/-- The positioned valley gives a flat fold when the lower two runs
share the upper run's marks and the last run extends beyond both. -/
theorem exists_layout_of_positioned_valley (first : Bool)
    (p : Mark) (rest bottom extra : List Mark) (y finish : Nat)
    (sub : (p :: rest).Sublist bottom)
    (bounds : ∀ m ∈ bottom, 3 ≤ m.1 ∧ m.1 < y ∧ m.1 % 3 = 0)
    (bottomFirst : ∃ m ∈ bottom, m.1 = 3)
    (far : ∀ m ∈ extra, y < m.1) (endFar : y < finish)
    (valid : check [⟨p.1-1,y,1,p :: rest⟩, ⟨y,0,0,bottom.reverse⟩, ⟨0,finish,2,extra⟩] = true) :
    let w := word [⟨p.1-1,y,1,p :: rest⟩, ⟨y,0,0,bottom.reverse⟩, ⟨0,finish,2,extra⟩]
    ∃ layout : TunnelWallOrder first w.get, extra = [] → ∀ q : Gap w, q ≠ Fin.last w.length →
      InsideTunnel (wallInterval layout.wallRank q) (wallInterval layout.wallRank (Fin.last w.length)) := by
  exact (exists_layout_of_positioned_valley_with_capped_east first p rest bottom extra y finish
    sub bounds bottomFirst far endFar valid).1

/-- The positioned valley folds with any ray suffix on its highest run. -/
theorem flatFoldable_of_positioned_valley (first : Bool)
    (p : Mark) (rest bottom extra : List Mark) (y finish : Nat)
    (sub : (p :: rest).Sublist bottom)
    (bounds : ∀ m ∈ bottom, 3 ≤ m.1 ∧ m.1 < y ∧ m.1 % 3 = 0)
    (bottomFirst : ∃ m ∈ bottom, m.1 = 3)
    (far : ∀ m ∈ extra, y < m.1) (endFar : y < finish)
    (valid : check [⟨p.1-1,y,1,p :: rest⟩, ⟨y,0,0,bottom.reverse⟩, ⟨0,finish,2,extra⟩] = true) :
    FlatFoldable (Assignment.fromJunctions first
      (word [⟨p.1-1,y,1,p :: rest⟩, ⟨y,0,0,bottom.reverse⟩, ⟨0,finish,2,extra⟩]).get) := by
  obtain ⟨layout, _⟩ := exists_layout_of_positioned_valley first p rest bottom extra y finish
    sub bounds bottomFirst far endFar valid
  exact (flatFoldable_iff_tunnelWallOrder _ _).mpr ⟨layout⟩

end MapFolding.GluingCandidate
