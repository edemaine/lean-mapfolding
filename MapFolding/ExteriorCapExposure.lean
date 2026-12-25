import MapFolding.ExteriorCapDiagram

/-! The enclosing caps expose both ports of the exterior order. -/

namespace MapFolding.TunnelInsertion

open StackAssembly TunnelWallOrder

/-- If an omitted tunnel encloses every retained tunnel, the
retained endpoint of its incident link is exposed on that page. -/
theorem PartialWallOrder.exposed_of_link_to_enclosing_tunnel
    {n : Nat} {first : Bool} {word : Fin n → Junction} {columns : Finset (Column n)}
    (layout : TunnelWallOrder first word) {g : Column n} (absent : g ∉ columns)
    {j : Fin n} (incident : IncidentCut columns g j)
    (enclosing : ∀ p ∈ columns, InsideTunnel (wallInterval layout.wallRank p) (wallInterval layout.wallRank g))
    (a : Bool) :
    (restrict layout columns).Exposed (j.val % 2) (a, portColumn g j) := by
  apply (exposed_iff_across_incident_cut layout absent incident a).mpr
  intro k kept _ b
  let p := link word k b
  have ends (q : Wall n) (mem : q.2 ∈ columns) :
      layout.wallRank (false, g) < layout.wallRank q ∧ layout.wallRank q < layout.wallRank (true, g) := by
    obtain ⟨lo, hi⟩ := enclosing q.2 mem
    have width := layout.ordered q.2
    rcases q with ⟨side, col⟩
    cases side
    · exact ⟨lo, width.trans hi⟩
    · exact ⟨(show layout.wallRank (false, g) < layout.wallRank (false, col) from lo).trans width, hi⟩
  have left := ends p.1 kept.1
  have right := ends p.2 kept.2
  change ¬ BetweenWalls (layout.wallRank p.1).val (layout.wallRank p.2).val
    (layout.wallRank (a ^^ (word j).switchWalls, g)).val
  cases tag : a ^^ (word j).switchWalls <;> simp only [BetweenWalls, ← Fin.lt_def] <;> exact
    fun between => between.elim (fun h => by
      first | exact left.1.not_gt h.1 | exact right.2.not_gt h.2)
      (fun h => by first | exact right.1.not_gt h.1 | exact left.2.not_gt h.2)

end MapFolding.TunnelInsertion

namespace MapFolding.DiagramSeparator

open ComponentAssembly GluingCandidate RayDiagram StackAssembly TunnelInsertion

section EnclosingCaps

variable {before inside after : List Junction} {enter leave : Junction}

local notation "wholeWord" => before ++ enter :: (inside ++ leave :: after)
local notation "cappedWord" => before ++ Junction.west :: Junction.east :: Junction.east :: after

set_option maxHeartbeats 1400000 in
/-- The caps of the shorter exterior drawing enclose every retained
column. Their incident links expose both ports of the exterior order. -/
theorem exists_exterior_order_of_enclosing_caps
    {x : WordPoint wholeWord → Nat} {xs : WordPoint cappedWord → Nat}
    {h : RunIndex wholeWord → Nat} {hs : RunIndex cappedWord → Nat}
    {line aHeight level start : Nat} {early middle back : List (Nat × Nat × Nat)}
    (order : WordDrawingOrder x h) (capOrder : WordDrawingOrder xs hs)
    (checked : check (drawWord x h) = true)
    (fullData : columnData (drawWord x h) = (early ++ [(aHeight,start,line)]) ++ middle ++ back)
    (capData : columnData (drawWord xs hs) = (early ++ [(aHeight,start,line + 1)]) ++
      [(level + 1,line + 1,0), (level,0,line)] ++ back)
    (earlyLength : early.length = before.length)
    (middleLength : middle.length = inside.length + 1)
    (startBelow : start < line)
    (outside : ∀ c ∈ (early ++ [(aHeight,start,line)]) ++ back,
      0 < c.2.1 ∧ c.2.1 ≤ line ∧ 0 < c.2.2 ∧ c.2.2 ≤ line)
    (rightSide : ∀ c ∈ middle, line ≤ c.2.1 ∧ line ≤ c.2.2)
    (low : ∀ g : Gap wholeWord, h (gapRun wholeWord g) < level)
    {first : Bool} (layout : TunnelWallOrder first (cappedWord).get)
    (compatible : RespectsTunnelNesting layout xs hs) :
    Nonempty (SideWallOrder x line h first false) := by
  let n := before.length
  let delta := inside.length - 1
  let front := early ++ [(aHeight,start,line)]
  let capFront := early ++ [(aHeight,start,line + 1)]
  let middleCaps : List (Nat × Nat × Nat) := [(level+1,line+1,0), (level,0,line)]
  have frontLength : front.length = n + 1 := by simp [front, n, earlyLength]
  have capFrontLength : capFront.length = n + 1 := by simp [capFront, n, earlyLength]
  obtain ⟨separator, originalExterior⟩ := of_split_column_data order fullData
    (fun c mem => ⟨(outside c mem).2.1, (outside c mem).2.2.2⟩) rightSide
  have outer (g : Gap wholeWord) : rightBlock x line g = false ↔
      g.val ≤ n ∨ n + inside.length + 2 ≤ g.val := by
    rw [originalExterior, frontLength, middleLength]
    omega
  let j : Fin (wholeWord).length := ⟨n, by simp [n]⟩
  let k : Fin (wholeWord).length := ⟨n + inside.length + 1, by simp [n]; omega⟩
  have joinsJ : joinsBlocks (rightBlock x line) j := by
    intro eq
    have h := (outer j.castSucc).mpr (Or.inl le_rfl)
    have bad := (outer j.succ).mp (eq ▸ h)
    change n + 1 ≤ n ∨ n + inside.length + 2 ≤ n + 1 at bad
    omega
  have joinsK : joinsBlocks (rightBlock x line) k := by
    intro eq
    have h := (outer k.succ).mpr (Or.inr (by change n + inside.length + 2 ≤ n + inside.length + 1 + 1; omega))
    have bad := (outer k.castSucc).mp (eq.symm ▸ h)
    change n + inside.length + 1 ≤ n ∨ n + inside.length + 2 ≤ n + inside.length + 1 at bad
    omega
  have aligned := (separator.joinsBlocks_iff.mp joinsJ).2.trans (separator.joinsBlocks_iff.mp joinsK).2.symm
  have parity := RayStationStack.coincident_point_parity order (drawWord_height_injective_of_check checked)
    (drawWord_stations_separate_of_check order checked) checked aligned
  have odd : inside.length % 2 = 1 := by
    change (n + 1) % 2 = (n + inside.length + 1 + 1) % 2 at parity
    omega
  let retained : Finset (Gap cappedWord) := Finset.univ.filter (fun p => p.val ≤ n ∨ n + 3 ≤ p.val)
  have retainedBounds (p : Gap cappedWord) : p ∈ retained ↔ p.val ≤ n ∨ n + 3 ≤ p.val := by simp [retained]
  let image := replacementExteriorColumn before inside after enter Junction.east leave Junction.west Junction.east
  have atLeft {g : Gap wholeWord} (h : g.val ≤ n) : (image g).val = g.val := ite_eq_left h
  have atRight {g : Gap wholeWord} (h : n < g.val) : (image g).val = g.val - delta := ite_eq_right h.not_ge
  have imageExterior (g : Gap wholeWord) (mem : g ∈ sideColumns x line false) : image g ∈ retained := by
    rw [mem_sideColumns, outer] at mem
    rw [retainedBounds]
    rcases mem with l | r
    · exact Or.inl ((atLeft l).trans_le l)
    · rw [atRight (by omega : n < g.val)]
      dsimp only [delta]
      omega
  have imageAll (p : Gap cappedWord) (mem : p ∈ retained) :
      ∃ g ∈ sideColumns x line false, image g = p := by
    rcases (retainedBounds p).mp mem with l | r
    · let g : Gap wholeWord := ⟨p.val, by simp [n] at l ⊢; omega⟩
      exact ⟨g, mem_sideColumns.mpr ((outer g).mpr (Or.inl l)), Fin.ext (atLeft l)⟩
    · let g : Gap wholeWord := ⟨p.val + delta, by
        have bound := p.isLt
        simp only [List.length_append, List.length_cons] at bound ⊢
        dsimp only [delta]
        omega⟩
      have lower : n + inside.length + 2 ≤ g.val := by
        change n + inside.length + 2 ≤ p.val + (inside.length - 1)
        omega
      refine ⟨g, mem_sideColumns.mpr ((outer g).mpr (Or.inr lower)), ?_⟩
      exact Fin.ext ((atRight (by omega : n < g.val)).trans (Nat.add_sub_cancel _ _))
  have exteriorGeometry (g : Gap wholeWord) (mem : g ∈ sideColumns x line false) :
      let p := image g
      goingRight wholeWord g.val = goingRight cappedWord p.val ∧
      h (gapRun wholeWord g) = hs (gapRun cappedWord p) ∧
      x (gapLeft wholeWord g) = xs (gapLeft cappedWord p) ∧
      x (gapRight wholeWord g) ≤ xs (gapRight cappedWord p) ∧
      x (gapLeft wholeWord g) < line ∧ 0 < x (gapRight wholeWord g) := by
    let d : Nat × Nat × Nat := (h (gapRun wholeWord g), x g.castSucc, x g.succ)
    let e : Nat × Nat × Nat := (hs (gapRun cappedWord (image g)), xs (image g).castSucc, xs (image g).succ)
    have oldRead := columnDataAtGap order g
    have newRead := columnDataAtGap capOrder (image g)
    change (columnData (drawWord x h))[g.val]? = some d at oldRead
    change (columnData (drawWord xs hs))[(image g).val]? = some e at newRead
    have compare : (d = e ∨ (d = (aHeight,start,line) ∧ e = (aHeight,start,line+1))) ∧ d ∈ front ++ back := by
      rw [fullData] at oldRead
      rw [capData] at newRead
      rcases (outer g).mp (mem_sideColumns.mp mem) with l | r
      · rw [atLeft l] at newRead
        simp only [List.append_assoc] at oldRead newRead
        rcases lt_or_eq_of_le l with before | atEnd
        · have before' : g.val < early.length := by rwa [earlyLength]
          rw [List.getElem?_append_left before'] at oldRead newRead
          have elem := List.getElem?_eq_some_iff.mp oldRead
          exact ⟨Or.inl (Option.some.inj (oldRead.symm.trans newRead)),
            List.mem_append_left _ (List.mem_append_left _ (elem.2 ▸ List.getElem_mem elem.1))⟩
        · have index : g.val = early.length := atEnd.trans earlyLength.symm
          rw [List.getElem?_append_right index.symm.le, index, Nat.sub_self] at oldRead newRead
          have older := (Option.some.inj oldRead).symm
          have newer := (Option.some.inj newRead).symm
          exact ⟨Or.inr ⟨older, newer⟩,
            List.mem_append_left _ (List.mem_append_right _ (older ▸ List.mem_singleton_self _))⟩
      · rw [show (early ++ [(aHeight,start,line)]) = front from rfl, List.append_assoc,
          List.getElem?_append_right (by rw [frontLength]; omega),
          List.getElem?_append_right (by rw [frontLength,middleLength]; omega)] at oldRead
        have newIndex : (image g).val = g.val - delta := atRight (by omega : n < g.val)
        have nBound : capFront.length + middleCaps.length ≤ (image g).val := by
          rw [capFrontLength,newIndex]
          change n + 1 + 2 ≤ g.val - (inside.length - 1)
          omega
        rw [show (early ++ [(aHeight,start,line+1)]) = capFront from rfl, List.append_assoc,
          List.getElem?_append_right (by omega : capFront.length ≤ (image g).val),
          List.getElem?_append_right (by omega : middleCaps.length ≤ (image g).val - capFront.length)] at newRead
        have offset : g.val - front.length - middle.length =
            (image g).val - capFront.length - middleCaps.length := by
          rw [frontLength, middleLength, capFrontLength, newIndex]
          change g.val - (n + 1) - (inside.length + 1) = g.val - (inside.length - 1) - (n + 1) - 2
          omega
        rw [offset] at oldRead
        have elem := List.getElem?_eq_some_iff.mp oldRead
        exact ⟨Or.inl (Option.some.inj (oldRead.symm.trans newRead)),
          List.mem_append_right _ (elem.2 ▸ List.getElem_mem elem.1)⟩
    have insideBounds := outside d compare.2
    have oldWidth := order.gaps g
    have newWidth := capOrder.gaps (image g)
    rcases compare.1 with eq | ⟨old, new⟩
    · have levelEq := congrArg Prod.fst eq
      have startEq := congrArg (fun v : Nat × Nat × Nat => v.2.1) eq
      have endEq := congrArg (fun v : Nat × Nat × Nat => v.2.2) eq
      change x g.castSucc = xs (image g).castSucc at startEq
      change x g.succ = xs (image g).succ at endEq
      change 0 < x g.castSucc ∧ x g.castSucc ≤ line ∧ 0 < x g.succ ∧ x g.succ ≤ line at insideBounds
      cases dir : goingRight wholeWord g.val <;> cases cDir : goingRight cappedWord (image g).val <;>
        simp only [gapLeft, gapRight, dir, cDir, Bool.false_eq_true, ↓reduceIte] at oldWidth newWidth ⊢
      · exact ⟨True.intro, levelEq, endEq, startEq.le, oldWidth.trans_le insideBounds.2.1, insideBounds.1⟩
      · omega
      · omega
      · exact ⟨True.intro, levelEq, startEq, endEq.le, oldWidth.trans_le insideBounds.2.2.2, insideBounds.2.2.1⟩
    · have levelOld : h (gapRun wholeWord g) = aHeight := congrArg Prod.fst old
      have levelNew : hs (gapRun cappedWord (image g)) = aHeight := congrArg Prod.fst new
      have startOld : x g.castSucc = start := congrArg (fun v : Nat × Nat × Nat => v.2.1) old
      have startNew : xs (image g).castSucc = start := congrArg (fun v : Nat × Nat × Nat => v.2.1) new
      have lastOld : x g.succ = line := congrArg (fun v : Nat × Nat × Nat => v.2.2) old
      have lastNew : xs (image g).succ = line + 1 := congrArg (fun v : Nat × Nat × Nat => v.2.2) new
      have linePositive : 0 < line := startBelow.pos
      have goes : goingRight wholeWord g.val = true := by
        cases dir : goingRight wholeWord g.val
        · simp only [gapLeft, gapRight, dir, Bool.false_eq_true, ↓reduceIte, startOld,lastOld] at oldWidth
          exact (startBelow.not_gt oldWidth).elim
        · rfl
      have cGoes : goingRight cappedWord (image g).val = true := by
        cases dir : goingRight cappedWord (image g).val
        · simp only [gapLeft, gapRight, dir, Bool.false_eq_true, ↓reduceIte, startNew,lastNew] at newWidth
          omega
        · rfl
      simp only [goes, cGoes, gapLeft, gapRight, ↓reduceIte, startOld,startNew,lastOld,lastNew]
      exact ⟨True.intro, levelOld.trans levelNew.symm, True.intro, Nat.le_succ _, startBelow, linePositive⟩
  let high : Gap cappedWord := ⟨n+1, by simp [n]⟩
  let cap : Gap cappedWord := ⟨n+2, by simp [n]⟩
  have geometryHigh : hs (gapRun cappedWord high) = level + 1 ∧
      xs (gapLeft cappedWord high) = 0 ∧ xs (gapRight cappedWord high) = line + 1 := by
    have atHigh := columnDataAtGap capOrder high
    rw [show columnData (drawWord xs hs) = capFront ++ middleCaps ++ back from capData, List.append_assoc,
      List.getElem?_append_right (by rw [capFrontLength]),
      show high.val = capFront.length from capFrontLength.symm, Nat.sub_self] at atHigh
    change some (level+1,line+1,0) = _ at atHigh
    have ht : hs (gapRun cappedWord high) = level + 1 :=
      (Prod.mk.inj (Option.some.inj atHigh)).1.symm
    have starts : xs high.castSucc = line + 1 :=
      (Prod.mk.inj (Option.some.inj atHigh)).2 |> congrArg Prod.fst |> Eq.symm
    have ends : xs high.succ = 0 :=
      (Prod.mk.inj (Option.some.inj atHigh)).2 |> congrArg Prod.snd |> Eq.symm
    have wide := capOrder.gaps high
    cases dir : goingRight cappedWord high.val <;>
      simp only [gapLeft, gapRight, dir, Bool.false_eq_true, ↓reduceIte] at wide ⊢
    · exact ⟨ht, ends, starts⟩
    · omega
  have geometryLow : hs (gapRun cappedWord cap) = level ∧
      xs (gapLeft cappedWord cap) = 0 ∧ xs (gapRight cappedWord cap) = line := by
    have atCap := columnDataAtGap capOrder cap
    rw [show columnData (drawWord xs hs) = capFront ++ middleCaps ++ back from capData, List.append_assoc,
      List.getElem?_append_right (by rw [capFrontLength]; exact Nat.le_succ _),
      show cap.val - capFront.length = 1 from by rw [capFrontLength]; change n+2-(n+1)=1; omega] at atCap
    change some (level,0,line) = _ at atCap
    have ht : hs (gapRun cappedWord cap) = level :=
      (Prod.mk.inj (Option.some.inj atCap)).1.symm
    have starts : xs cap.castSucc = 0 :=
      (Prod.mk.inj (Option.some.inj atCap)).2 |> congrArg Prod.fst |> Eq.symm
    have ends : xs cap.succ = line :=
      (Prod.mk.inj (Option.some.inj atCap)).2 |> congrArg Prod.snd |> Eq.symm
    have wide := capOrder.gaps cap
    cases dir : goingRight cappedWord cap.val <;>
      simp only [gapLeft, gapRight, dir, Bool.false_eq_true, ↓reduceIte] at wide ⊢
    · omega
    · exact ⟨ht, starts, ends⟩
  have enclosing (p : Gap cappedWord) (mem : p ∈ retained) :
      InsideTunnel (wallInterval layout.wallRank p) (wallInterval layout.wallRank high) ∧
      InsideTunnel (wallInterval layout.wallRank p) (wallInterval layout.wallRank cap) := by
    obtain ⟨g, inSide, rfl⟩ := imageAll p mem
    obtain ⟨_, levelEq, leftEq, rightLe, leftBefore, rightAfter⟩ := exteriorGeometry g inSide
    have rightPositive := rightAfter.trans_le rightLe
    have leftBefore' : xs (gapLeft cappedWord (image g)) < line := leftEq ▸ leftBefore
    have lower : hs (gapRun cappedWord (image g)) < level := levelEq ▸ low g
    exact ⟨compatible _ _ (by rw [geometryHigh.1]; exact lower.trans (Nat.lt_succ_self _))
        ⟨by rw [geometryHigh.2.2]; exact leftBefore'.trans (Nat.lt_succ_self _),
          by rwa [geometryHigh.2.1]⟩,
      compatible _ _ (by rwa [geometryLow.1])
        ⟨by rwa [geometryLow.2.2], by rwa [geometryLow.2.1]⟩⟩
  let old := PartialWallOrder.restrict layout retained
  refine ⟨exteriorWallOrderOfReplacement
    (replacementFirst := Junction.west) (replacementLast := Junction.east) (turn := Junction.east)
    odd outer retainedBounds old (fun g gm => (exteriorGeometry g gm).1) ?_ ?_⟩
  · intro g t gm tm overlap lower
    obtain ⟨_, hg, lg, rg, _, _⟩ := exteriorGeometry g gm
    obtain ⟨_, ht, lt, rt, _, _⟩ := exteriorGeometry t tm
    have newOverlap : GapOverlap xs (image g) (image t) :=
      ⟨lg ▸ overlap.1.trans_le rt, lt ▸ overlap.2.trans_le rg⟩
    exact compatible (image g) (image t) (by rw [← hg, ← ht]; exact lower) newOverlap
  · intro cut boundary p incident mem a
    rcases boundary with first | last
    · have atCap : cut.succ = high := Fin.ext (by change cut.val + 1 = n + 1; rw [first])
      have absent : high ∉ retained := by
        rw [retainedBounds]
        change ¬ (n + 1 ≤ n ∨ n + 3 ≤ n + 1)
        omega
      have atPort : p = cut.castSucc := incident.resolve_right (fun eq => absent (atCap ▸ eq ▸ mem))
      have incidentCut : IncidentCut retained high cut := Or.inr ⟨atCap, atPort ▸ mem⟩
      have free := PartialWallOrder.exposed_of_link_to_enclosing_tunnel layout absent incidentCut
        (fun q qm => (enclosing q qm).1) a
      have notSame : p ≠ high := fun eq => absent (eq ▸ mem)
      simpa only [portColumn, ← atPort, ite_eq_right notSame] using free
    · have atCap : cut.castSucc = cap := Fin.ext last
      have absent : cap ∉ retained := by
        rw [retainedBounds]
        change ¬ (n + 2 ≤ n ∨ n + 3 ≤ n + 2)
        omega
      have atPort : p = cut.succ := incident.resolve_left (fun eq => absent (atCap ▸ eq ▸ mem))
      have incidentCut : IncidentCut retained cap cut := Or.inl ⟨atCap, atPort ▸ mem⟩
      have free := PartialWallOrder.exposed_of_link_to_enclosing_tunnel layout absent incidentCut
        (fun q qm => (enclosing q qm).2) a
      simpa only [portColumn, ite_eq_left atCap, ← atPort] using free

end EnclosingCaps

end MapFolding.DiagramSeparator
