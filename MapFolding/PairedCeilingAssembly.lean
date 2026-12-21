import MapFolding.PairedCeilingOrders
import MapFolding.RayChainAssembly

namespace MapFolding.DiagramSeparator

open RayDiagram ComponentAssembly GluingCandidate StackAssembly TunnelInsertion

def twoCutIndex {w : List Junction} (x : WordPoint w → Nat) (left right : Nat)
    (g : Gap w) : Fin 3 :=
  if rightBlock x right g then 2 else if rightBlock x left g then 1 else 0

private theorem rightBlock_mono_cut {w : List Junction} {x : WordPoint w → Nat} {left right : Nat}
    (apart : left < right) (p : Gap w) :
    rightBlock x right p = true → rightBlock x left p = true :=
  fun atRight => decide_eq_true (apart.le.trans (of_decide_eq_true atRight))

set_option maxHeartbeats 950000 in
private def twoSeparatorChain {w : List Junction} {x : WordPoint w → Nat} {h : RunIndex w → Nat}
    {left right : Nat} {first : Bool}
    (ord : WordDrawingOrder x h) (inj : Function.Injective h)
    (stations : ∀ {s t}, IsStation w s → x s = x t → s = t) (checked : check (drawWord x h) = true)
    (firstSep : DiagramSeparator x left) (secondSep : DiagramSeparator x right) (apart : left < right)
    {j k : Fin w.length} (jRay : (w.get j).switchWalls = true) (kRay : (w.get k).switchWalls = true)
    (atJ : x (markerPoint j) = left) (atK : x (markerPoint k) = right)
    (pages : j.val % 2 ≠ k.val % 2)
    (direction : RayStationStack.leftBelow first w j = RayStationStack.leftBelow first w k) :
    RayChainPartition first x Finset.univ 2 := by
  let index := twoCutIndex x left right
  have align {u t : Fin w.length} (ur : (w.get u).switchWalls = true) (tr : (w.get t).switchWalls = true)
      (eq : x (markerPoint u) = x (markerPoint t)) :
      u.val % 2 = t.val % 2 ∧ RayStationStack.leftBelow first w u = RayStationStack.leftBelow first w t := by
    obtain ⟨letter, parity⟩ := RayStationStack.aligned_agree ord inj (fun {_ _} => stations) checked ur tr eq
    exact ⟨parity, by rw [RayStationStack.leftBelow, RayStationStack.leftBelow, parity, letter]⟩
  refine ⟨index, fun i => if i.val = 0 then left else right, j.val % 2,
    fun _ => RayStationStack.leftBelow first w j, ?_, ?_⟩
  · intro g g' _ _ overlap
    have leftEq := firstSep.same_block_of_overlap overlap
    have rightEq := secondSep.same_block_of_overlap overlap
    unfold index twoCutIndex
    rw [leftEq, rightEq]
  · intro t _ different
    by_cases leftCross : joinsBlocks (rightBlock x left) t
    · obtain ⟨tr, hit⟩ := firstSep.joinsBlocks_iff.mp leftCross
      obtain ⟨before, after⟩ := firstSep.geometric_blocks leftCross
      have noR : rightBlock x right (leftTunnelColumn w t) = false := by
        cases rightAt : rightBlock x right (leftTunnelColumn w t)
        · rfl
        · exact Bool.noConfusion (before.symm.trans (rightBlock_mono_cut apart _ rightAt))
      obtain ⟨_, rightStart⟩ := adjacent_ray_gaps t tr
      have noR' : rightBlock x right (rightTunnelColumn w t) = false := by
        unfold rightBlock
        rw [rightStart, hit]
        exact decide_eq_false apart.not_ge
      obtain ⟨page, dir⟩ := align tr jRay (hit.trans atJ.symm)
      refine ⟨0, tr, ?_, ?_, hit, ?_, dir⟩
      · simp [index, twoCutIndex, before, noR]
      · simp [index, twoCutIndex, after, noR']
      · simpa [Nat.mod_mod] using page
    · have rightCross : joinsBlocks (rightBlock x right) t := by
        by_contra no
        have leftEq := not_not.mp leftCross
        have rightEq := not_not.mp no
        apply different
        simp only [index, twoCutIndex, leftEq, rightEq]
      obtain ⟨tr, hit⟩ := secondSep.joinsBlocks_iff.mp rightCross
      obtain ⟨before, after⟩ := secondSep.geometric_blocks rightCross
      have atL (p : Gap w) (pm : p = t.castSucc ∨ p = t.succ) :
          rightBlock x left p = true := by
        have same := not_not.mp leftCross
        have ⟨_, rightStart⟩ := adjacent_ray_gaps t tr
        have rightSide := rightBlock_mono_cut apart _ after
        unfold rightTunnelColumn at rightSide
        split at rightSide
        all_goals
          rcases pm with rfl | rfl
          all_goals first | exact rightSide | rwa [same] | rwa [← same]
      have route : leftTunnelColumn w t = t.castSucc ∨ leftTunnelColumn w t = t.succ := by
        unfold leftTunnelColumn
        split <;> simp
      obtain ⟨page, dir⟩ := align tr kRay (hit.trans atK.symm)
      refine ⟨1, tr, ?_, ?_, hit, ?_, dir.trans direction.symm⟩
      · simp [index, twoCutIndex, before, atL _ route]
      · simp [index, twoCutIndex, after]
      · change t.val % 2 = (j.val % 2 + 1) % 2
        omega

end MapFolding.DiagramSeparator

namespace MapFolding.DiagramSeparator

open RayDiagram ComponentAssembly GluingCandidate StackAssembly TunnelInsertion

private def childOrderAtPart {w : List Junction} {x : WordPoint w → Nat} {h : RunIndex w → Nat}
    {first : Bool} (chain : RayChainPartition first x (Finset.univ : Finset (Gap w)) 2)
    {i : Fin 3} {cols : Finset (Gap w)} (same : chain.part i = cols)
    (order : PartialWallOrder first w.get cols)
    (contains : ∀ {p q}, p ∈ cols → q ∈ cols → GapOverlap x p q →
      h (gapRun w p) < h (gapRun w q) →
      InsideTunnel (coordinateInterval order.coord p) (coordinateInterval order.coord q))
    (exposed : ∀ j, ¬ RetainedCut cols j → ∀ {p}, p ∈ cols →
      (p = j.castSucc ∨ p = j.succ) → ∀ a, order.Exposed (j.val % 2) (a,p)) :
    chain.ChildOrder h i := by
  subst cols
  exact ⟨order, contains, exposed⟩

private theorem side_order_exposed_at_leaving_cut {w : List Junction} {x : WordPoint w → Nat}
    {h : RunIndex w → Nat} {line : Nat} {first side : Bool} (walls : SideWallOrder x line h first side)
    (j : Fin w.length) (leaves : ¬ RetainedCut (sideColumns x line side) j)
    {p : Gap w} (pm : p ∈ sideColumns x line side) (incident : p = j.castSucc ∨ p = j.succ) (a : Bool) :
    walls.order.Exposed (j.val % 2) (a,p) := by
  apply walls.exposed _ incident pm a
  intro same
  have iffSide : j.castSucc ∈ sideColumns x line side ↔ j.succ ∈ sideColumns x line side := by
    simp only [mem_sideColumns, same]
  apply leaves
  rcases incident with rfl | rfl
  · exact ⟨pm, iffSide.mp pm⟩
  · exact ⟨iffSide.mpr pm, pm⟩

private def twoSeparatorRank (advance : Bool) : RayChain.EndOrder 2 (fun _ => advance) False False where
  rank i := if advance then i else 2 - i
  distinct := by
    intro i j hi hj eq
    cases advance <;> simp at eq <;> omega
  step := by
    intro i hi
    cases advance
    · simp only [Bool.false_eq_true, ite_false]
      omega
    · simp
  links := by
    intro j k hj hk ne parity
    omega
  startFree := False.elim
  finishFree := False.elim

/-- Three exposed pieces assemble in geometric order or its reverse
when the two interfaces have the same direction on opposite pages. -/
theorem assemble_two_separators {w : List Junction} {x : WordPoint w → Nat} {h : RunIndex w → Nat}
    {left right : Nat} {first : Bool}
    (ord : WordDrawingOrder x h) (inj : Function.Injective h)
    (stations : ∀ {s t}, IsStation w s → x s = x t → s = t) (checked : check (drawWord x h) = true)
    (firstSep : DiagramSeparator x left) (secondSep : DiagramSeparator x right) (apart : left < right)
    {j k : Fin w.length} (jRay : (w.get j).switchWalls = true) (kRay : (w.get k).switchWalls = true)
    (atJ : x (markerPoint j) = left) (atK : x (markerPoint k) = right)
    (pages : j.val % 2 ≠ k.val % 2)
    (direction : RayStationStack.leftBelow first w j = RayStationStack.leftBelow first w k)
    (before : SideWallOrder x left h first false) (middle : MiddleWallOrder x h left right first)
    (after : SideWallOrder x right h first true) :
    ∃ order : PartialWallOrder first w.get Finset.univ,
      (∀ {p q}, GapOverlap x p q → h (gapRun w p) < h (gapRun w q) →
        InsideTunnel (coordinateInterval order.coord p) (coordinateInterval order.coord q)) ∧
      ∀ p q : Wall w.length, twoCutIndex x left right p.2 < twoCutIndex x left right q.2 →
        if RayStationStack.leftBelow first w j then order.coord p < order.coord q else order.coord q < order.coord p := by
  let chain := twoSeparatorChain ord inj (fun {_ _} => stations) checked firstSep secondSep apart
    jRay kRay atJ atK pages direction
  have index (g : Gap w) : chain.index g = twoCutIndex x left right g := rfl
  have part₀ : chain.part 0 = sideColumns x left false := by
    ext g
    simp only [chain.mem_part, Finset.mem_univ, true_and, index, mem_sideColumns, twoCutIndex]
    cases rightAt : rightBlock x right g
    · cases rightBlock x left g <;> decide
    · simp [rightBlock_mono_cut apart g rightAt]
  have part₁ : chain.part 1 = middleColumns x left right := by
    ext g
    simp only [chain.mem_part, Finset.mem_univ, true_and, index, mem_middleColumns, twoCutIndex]
    cases rightBlock x right g <;> cases rightBlock x left g <;> decide
  have part₂ : chain.part 2 = sideColumns x right true := by
    ext g
    simp only [chain.mem_part, Finset.mem_univ, true_and, index, mem_sideColumns, twoCutIndex]
    cases rightBlock x right g <;> cases rightBlock x left g <;> decide
  let children : ∀ i, chain.ChildOrder h i := fun i => Fin.cases
    (childOrderAtPart chain part₀ before.order (fun {_ _} => before.contains) (side_order_exposed_at_leaving_cut before))
    (fun i => Fin.cases
      (childOrderAtPart chain part₁ middle.order (fun {_ _} => middle.contains) middle.exposed)
      (fun i => Fin.cases
        (childOrderAtPart chain part₂ after.order (fun {_ _} => after.contains) (side_order_exposed_at_leaving_cut after))
        (fun i => Fin.elim0 i) i) i) i
  let strip : RayChain.EndOrder 2 chain.advance False False :=
    twoSeparatorRank (RayStationStack.leftBelow first w j)
  obtain ⟨layout, contains, _, across, _⟩ := chain.assemble_with_rank_comparisons ord inj children strip
  refine ⟨layout, fun {_ _} => contains (Finset.mem_univ _) (Finset.mem_univ _), ?_⟩
  intro p q pq
  have lt : chain.index p.2 < chain.index q.2 := pq
  have pBound := (chain.index p.2).isLt
  have qBound := (chain.index q.2).isLt
  cases dir : RayStationStack.leftBelow first w j
  · apply (across lt.ne.symm).mpr
    change (if RayStationStack.leftBelow first w j then (chain.index q.2).val else 2 - (chain.index q.2).val) <
      (if RayStationStack.leftBelow first w j then (chain.index p.2).val else 2 - (chain.index p.2).val)
    simp only [dir, Bool.false_eq_true, ite_false]
    change (chain.index p.2).val < (chain.index q.2).val at lt
    omega
  · apply (across lt.ne).mpr
    simpa [strip, twoSeparatorRank, dir] using lt

end MapFolding.DiagramSeparator

namespace MapFolding.RayFaceAccounting

open GluingCandidate ComponentAssembly RayDiagram RayMatching

/-- The two marks inserted into an unmarked run occupy consecutive
junctions. Their opposing compass labels prescribe the same block
direction on the two pages. -/
theorem isolatedRayPair_opposite_pages {runs : List Run} (pair : IsolatedRayPair runs)
    (unmarked : pair.run.marks = []) (checked : check pair.diagram = true)
    {xs : WordPoint (word pair.diagram) → Nat} {hs : RunIndex (word pair.diagram) → Nat}
    (ord : WordDrawingOrder xs hs) (inj : Function.Injective hs) (draw : drawWord xs hs = pair.diagram) :
    ∃ j k : Fin (word pair.diagram).length,
      (word pair.diagram |>.get j).switchWalls = true ∧ (word pair.diagram |>.get k).switchWalls = true ∧
      xs (markerPoint j) = pair.left ∧ xs (markerPoint k) = pair.right ∧
      (j.val + 1 = k.val ∨ k.val + 1 = j.val) ∧ j.val % 2 ≠ k.val % 2 ∧
      hs (gapRun (word pair.diagram) j.castSucc) = pair.run.height ∧
      hs (gapRun (word pair.diagram) k.castSucc) = pair.run.height ∧
      ∀ first, RayStationStack.leftBelow first (word pair.diagram) j =
        RayStationStack.leftBelow first (word pair.diagram) k := by
  classical
  let w := word pair.diagram
  let roof := pair.update pair.run
  have roofMem : roof ∈ drawWord xs hs := draw.symm ▸ List.mem_map_of_mem pair.member
  have ends : pair.prefixMarks = [] ∧ pair.suffixMarks = [] :=
    List.append_eq_nil_iff.mp (pair.oldMarks.symm.trans unmarked)
  have marks (m : Mark) : m ∈ roof.marks ↔
      m = (pair.left, pair.label) ∨ m = (pair.right, pair.label.reflectRows) := by
    change m ∈ (pair.update pair.run).marks ↔ _
    cases heading : pair.run.forward <;>
      simp [IsolatedRayPair.update, IsolatedRayPair.marks, ends.1, ends.2, heading, or_comm]
  obtain ⟨j, c, jLabel, jLevel, leftAt⟩ := drawWord_mark_origin_of_order ord roofMem (marks _ |>.mpr (Or.inl rfl))
  obtain ⟨k, d, kLabel, kLevel, rightAt⟩ := drawWord_mark_origin_of_order ord roofMem (marks _ |>.mpr (Or.inr rfl))
  have jRay : (w.get j).switchWalls = true := (switchWalls_eq_isRay j).trans (by simp [jLabel])
  have kRay : (w.get k).switchWalls = true := (switchWalls_eq_isRay k).trans (by simp [kLabel])
  have atJ : xs (markerPoint j) = pair.left := (congrArg Prod.fst leftAt).symm
  have atK : xs (markerPoint k) = pair.right := (congrArg Prod.fst rightAt).symm
  have ne : j ≠ k := fun eq => pair.apart.ne (atJ.symm.trans (eq ▸ atK))
  have getOnRoof {r : Run} (rm : r ∈ drawWord xs hs) (eq : r.height = roof.height) : r = roof := by
    have nodup := heights_nodup_of_check (draw.symm ▸ checked)
    obtain ⟨i, hi, ri⟩ := List.mem_iff_getElem.mp rm
    obtain ⟨k, hk, rk⟩ := List.mem_iff_getElem.mp roofMem
    have index := (nodup.getElem_inj_iff (hi := by simpa using hi) (hj := by simpa using hk)).mp
      (by simpa [ri, rk] using eq)
    subst k
    exact ri.symm.trans rk
  have roofGap {a b : Gap w} (aRoof : hs (gapRun w a) = roof.height)
      (bRoof : hs (gapRun w b) = roof.height) (p : Gap w) (lo : a ≤ p) (hi : p ≤ b) :
      hs (gapRun w p) = roof.height := by
    have same : gapRun w a = gapRun w b := inj (aRoof.trans bRoof.symm)
    have minLevel := runNumber_mono w (show a.val ≤ p.val from lo)
    have maxLevel := runNumber_mono w (show p.val ≤ b.val from hi)
    have reads := congrArg Fin.val same
    change runNumber w a.val = runNumber w b.val at reads
    have pRun : gapRun w p = gapRun w a := Fin.ext (by change runNumber w p.val = runNumber w a.val; omega)
    exact (congrArg hs pRun).trans aRoof
  have atTop (u : Fin w.length) (a : hs (gapRun w u.castSucc) = roof.height)
      (b : hs (gapRun w u.succ) = roof.height) : u = j ∨ u = k := by
    have ray : (w.get u).switchWalls = true := by
      cases kind : w.get u
      · rfl
      · rfl
      · exact ((ord.east u kind).ne (b.trans a.symm)).elim
      · exact ((ord.west u kind).ne (a.trans b.symm)).elim
    obtain ⟨color, isRay⟩ := Option.isSome_iff_exists.mp ((switchWalls_eq_isRay u).symm.trans ray)
    obtain ⟨r, rm, level, hit⟩ := drawWord_mark_of_order ord isRay
    have same := getOnRoof rm (level.trans a)
    rw [same] at hit
    rcases (marks _).mp hit with left | right
    · exact Or.inl (RayParity.ray_eq_of_same_height_and_x ord.gaps inj ray jRay (a.trans jLevel)
        ((congrArg Prod.fst left).trans atJ.symm))
    · exact Or.inr (RayParity.ray_eq_of_same_height_and_x ord.gaps inj ray kRay (a.trans kLevel)
        ((congrArg Prod.fst right).trans atK.symm))
  have adjacent {a b : Fin w.length} (lo : a < b)
      (aTop : hs (gapRun w a.castSucc) = roof.height) (bTop : hs (gapRun w b.castSucc) = roof.height)
      (names : (a = j ∧ b = k) ∨ (a = k ∧ b = j)) : a.val + 1 = b.val := by
    by_contra neq
    let u : Fin w.length := ⟨a.val + 1, by have := b.isLt; change a.val < b.val at lo; omega⟩
    have loU : a < u := Nat.lt_succ_self _
    have hiU : u < b := by change a.val + 1 < b.val; change a.val < b.val at lo; omega
    have before : a.castSucc ≤ u.castSucc := (Fin.castSucc_le_castSucc_iff).mpr loU.le
    have after : u.succ ≤ b.castSucc := by
      change u.val + 1 ≤ b.val
      exact Nat.succ_le_of_lt hiU
    have aRoof := roofGap aTop bTop u.castSucc before (Fin.castSucc_lt_succ.le.trans after)
    have bRoof := roofGap aTop bTop u.succ (before.trans Fin.castSucc_lt_succ.le) after
    rcases names with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact (atTop u aRoof bRoof).elim loU.ne.symm hiU.ne
    · exact (atTop u aRoof bRoof).elim hiU.ne loU.ne.symm
  have next : j.val + 1 = k.val ∨ k.val + 1 = j.val :=
    (lt_or_gt_of_ne ne).elim
      (fun lo => Or.inl (adjacent lo jLevel.symm kLevel.symm (Or.inl ⟨rfl, rfl⟩)))
      (fun lo => Or.inr (adjacent lo kLevel.symm jLevel.symm (Or.inr ⟨rfl, rfl⟩)))
  have parity : j.val % 2 ≠ k.val % 2 := by rcases next with h | h <;> omega
  refine ⟨j, k, jRay, kRay, atJ, atK, next, parity, jLevel.symm, kLevel.symm, ?_⟩
  intro first
  have jColor := congrArg Prod.snd leftAt
  have kColor := congrArg Prod.snd rightAt
  change pair.label = c at jColor
  change pair.label.reflectRows = d at kColor
  rw [← jColor] at jLabel
  rw [← kColor] at kLabel
  unfold RayStationStack.leftBelow
  have parityBit : decide (j.val % 2 = 0) = !decide (k.val % 2 = 0) := by
    by_cases a : j.val % 2 = 0 <;> by_cases b : k.val % 2 = 0 <;> simp [a,b] <;> omega
  rw [parityBit]
  change (first ^^ (!decide (k.val % 2 = 0) ^^ (w.get j == .south))) =
    (first ^^ (decide (k.val % 2 = 0) ^^ (w.get k == .south)))
  change toRay (w.get j) = some pair.label at jLabel
  change toRay (w.get k) = some pair.label.reflectRows at kLabel
  cases color : pair.label <;> cases jKind : w.get j <;> cases kKind : w.get k <;>
    rw [jKind] at jLabel <;> rw [kKind] at kLabel <;>
    simp [toRay, color, Ray.reflectRows] at jLabel kLabel <;>
    cases first <;> cases decide (k.val % 2 = 0) <;> rfl

end MapFolding.RayFaceAccounting

namespace MapFolding.RayFaceAccounting

open GluingCandidate ComponentAssembly RayDiagram DiagramSeparator StackAssembly TunnelInsertion

/-- Assemble a checked augmented drawing with the three geometric
pieces occupying separate blocks of the wall order. -/
theorem exists_assembled_paired_ceiling
    {w : List Junction} {x : WordPoint w → Nat} {h : RunIndex w → Nat}
    (order : WordDrawingOrder x h) (injective : Function.Injective h)
    (checked : check (drawWord x h) = true) {g : Gap w} (covered : GapCovered x h g)
    (highest : ∀ p : Gap w, p ≠ g → h (gapRun w p) < h (gapRun w g))
    (unmarked : (gapSegment order injective g).run.marks = [])
    (seen : ∃ j, VisibleToGap x h j g)
    (smaller : ∀ u : List Junction, drawingSize u < drawingSize w → CompatibleDrawingOrders u)
    (first : Bool) :
    ∃ (pair : IsolatedRayPair (drawWord x h))
      (xs : WordPoint (word pair.diagram) → Nat) (hs : RunIndex (word pair.diagram) → Nat),
      WordDrawingOrder xs hs ∧ Function.Injective hs ∧ drawWord xs hs = pair.diagram ∧
      check pair.diagram = true ∧ pair.run = (gapSegment order injective g).run ∧
      DiagramSeparator xs pair.left ∧ DiagramSeparator xs pair.right ∧
      ∃ j k : Fin (word pair.diagram).length,
        ((word pair.diagram).get j).switchWalls = true ∧ ((word pair.diagram).get k).switchWalls = true ∧
        xs (markerPoint j) = pair.left ∧ xs (markerPoint k) = pair.right ∧
        (j.val + 1 = k.val ∨ k.val + 1 = j.val) ∧ j.val % 2 ≠ k.val % 2 ∧
        hs (gapRun (word pair.diagram) j.castSucc) = pair.run.height ∧
        hs (gapRun (word pair.diagram) k.castSucc) = pair.run.height ∧
        ∃ layout : PartialWallOrder first (word pair.diagram).get Finset.univ,
          (∀ {p q}, GapOverlap xs p q → hs (gapRun (word pair.diagram) p) < hs (gapRun (word pair.diagram) q) →
            InsideTunnel (coordinateInterval layout.coord p) (coordinateInterval layout.coord q)) ∧
          ∀ p q : Wall (word pair.diagram).length,
            twoCutIndex xs pair.left pair.right p.2 < twoCutIndex xs pair.left pair.right q.2 →
            if RayStationStack.leftBelow first (word pair.diagram) j
            then layout.coord p < layout.coord q else layout.coord q < layout.coord p := by
  obtain ⟨pair, xs, hs, ord, inj, draw, stations, valid, roof, left, right, ⟨outerL⟩, ⟨middle⟩, ⟨outerR⟩⟩ :=
    exists_orders_of_paired_ceiling order injective checked covered highest unmarked seen smaller first
  obtain ⟨j, k, jRay, kRay, atJ, atK, next, parity, jLevel, kLevel, direction⟩ :=
    isolatedRayPair_opposite_pages pair (roof.symm ▸ unmarked) valid ord inj draw
  obtain ⟨layout, nesting, compare⟩ := assemble_two_separators ord inj (fun {_ _} => stations)
    (draw.symm ▸ valid) left right pair.apart jRay kRay atJ atK parity (direction first) outerL middle outerR
  exact ⟨pair, xs, hs, ord, inj, draw, valid, roof, left, right, j, k, jRay, kRay, atJ, atK, next,
    parity, jLevel, kLevel, layout, nesting, compare⟩

end MapFolding.RayFaceAccounting
