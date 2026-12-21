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
/-- The two separator interfaces, indexed in geometric order. -/
def twoSeparatorChain {w : List Junction} {x : WordPoint w → Nat} {h : RunIndex w → Nat}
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

namespace MapFolding.RayFaceAccounting

open RayMatching RayDiagram.IsolatedRayPair RayDiagram RayDiagram.Segment DiagramSeparator ComponentAssembly GluingCandidate

private theorem capColumnData_append (rs ss : List Run) :
    columnData (rs ++ ss) = columnData rs ++ columnData ss := by
  simp only [columnData, Segment.height, all_traversalData, List.flatMap_append]

private theorem columnData_through_run_length (before : List Run) (r : Run) :
    (word (before ++ [r])).length = (columnData before).length + r.marks.length := by
  induction before with
  | nil =>
    change (markWord r.marks ++ nextTurn r [] ++ word []).length = _
    simp [markWord, nextTurn, word, columnData, Segment.all]
  | cons a past ih =>
    change (markWord a.marks ++ nextTurn a (past ++ [r]) ++ word (past ++ [r])).length =
      (columnData ([a] ++ past)).length + r.marks.length
    have connector : (nextTurn a (past ++ [r])).length = 1 := by cases past <;> simp [nextTurn]
    have cols : (columnData [a]).length = a.marks.length + 1 := by
      simp [columnData, Segment.height, all_traversalData, List.length_zip, Run.points]
    rw [List.length_append, List.length_append, connector, ih,
      capColumnData_append, List.length_append, cols]
    simp [markWord, Nat.add_assoc]

/-- An insertion into an unmarked run replaces exactly the datum
of that gap by three consecutive columns and adds exactly the two
ray letters at the corresponding position in the word. -/
theorem isolatedRayPair_replace_at_gap
    {w : List Junction} {x : WordPoint w → Nat} {h : RunIndex w → Nat}
    (order : WordDrawingOrder x h) (injective : Function.Injective h) (checked : check (drawWord x h) = true)
    {g : Gap w} (highest : ∀ p : Gap w, p ≠ g → h (gapRun w p) < h (gapRun w g))
    (pair : IsolatedRayPair (drawWord x h)) (onRoof : pair.run = (gapSegment order injective g).run)
    (unmarked : pair.run.marks = []) :
    let a := if pair.run.forward then pair.left else pair.right
    let b := if pair.run.forward then pair.right else pair.left
    let roof := gapDatum x h g
    columnData pair.diagram =
      (columnData (drawWord x h)).take g.val ++
        [(roof.1, roof.2.1, a), (roof.1, a, b), (roof.1, b, roof.2.2)] ++
        (columnData (drawWord x h)).drop (g.val + 1) ∧
    word pair.diagram = w.take g.val ++ markWord pair.marks ++ w.drop g.val := by
  classical
  let runs := drawWord x h
  obtain ⟨before, after, atRun⟩ := List.append_of_mem pair.member
  have distinct := (heights_nodup_of_check checked).of_map _
  rw [atRun] at distinct
  have noBefore (r : Run) (mem : r ∈ before) : r ≠ pair.run :=
    (List.nodup_append.mp distinct).2.2 r mem pair.run List.mem_cons_self
  have noAfter : pair.run ∉ after := (List.nodup_cons.mp (List.nodup_append.mp distinct).2.1).1
  have unchanged (rs : List Run) (absent : ∀ r ∈ rs, r ≠ pair.run) : rs.map pair.update = rs := by
    calc
      rs.map pair.update = rs.map id := List.map_congr_left fun r hr => by
        cases r
        simp [IsolatedRayPair.update, absent _ hr]
      _ = rs := List.map_id rs
  have augmented : pair.diagram = before ++ pair.update pair.run :: after := by
    simp only [IsolatedRayPair.diagram, atRun, List.map_append, List.map_cons, unchanged before noBefore,
      unchanged after (fun r mem eq => noAfter (eq ▸ mem))]
  have ends : pair.prefixMarks = [] ∧ pair.suffixMarks = [] :=
    List.append_eq_nil_iff.mp (pair.oldMarks.symm.trans unmarked)
  let old := (pair.run.height, pair.run.start, pair.run.finish)
  let a := if pair.run.forward then pair.left else pair.right
  let b := if pair.run.forward then pair.right else pair.left
  have originalData : columnData [pair.run] = [old] := by
    simp [columnData, Segment.height, all_traversalData, Run.points, unmarked, old]
  have addedData : columnData [pair.update pair.run] =
      [(old.1, old.2.1, a), (old.1, a, b), (old.1, b, old.2.2)] := by
    cases head : pair.run.forward <;>
      simp [columnData, Segment.height, all_traversalData, Run.points, IsolatedRayPair.update,
        ends.1, ends.2, IsolatedRayPair.marks, head, old, a, b]
  have originalColumns : columnData runs = columnData before ++ [old] ++ columnData after := by
    rw [show runs = before ++ [pair.run] ++ after from by simpa using atRun,
      capColumnData_append, capColumnData_append, originalData]
  have middle : (columnData before).length < w.length + 1 := by
    have data : columnData runs = _ := (Segment.all_traversalData runs).trans (drawWord_traversalData order)
    have total : (columnData runs).length = w.length + 1 := by rw [data]; simp
    rw [originalColumns] at total
    simp only [List.length_append, List.length_singleton] at total
    omega
  let p : Gap w := ⟨(columnData before).length, middle⟩
  have atP : (columnData runs)[p.val]? = some old := by
    rw [originalColumns, List.getElem?_append_left]
    · simp [p]
    · simp [p]
  have exactP := Option.some.inj (atP.symm.trans (columnDataAtGap order p))
  have hAt : h (gapRun w p) = h (gapRun w g) :=
    (congrArg Prod.fst exactP).symm.trans ((congrArg Run.height onRoof).trans (gapSegment_height order injective g))
  have eq : p = g := by
    by_contra other
    exact (highest p other).ne hAt
  have cutIndex : (columnData before).length = g.val := congrArg Fin.val eq
  have dataEq : old = gapDatum x h g := eq ▸ exactP
  refine ⟨?_, ?_⟩
  · rw [show pair.diagram = before ++ [pair.update pair.run] ++ after from by simpa using augmented,
      capColumnData_append, capColumnData_append, addedData, ← dataEq, ← cutIndex]
    change _ = (columnData runs).take _ ++ _ ++ (columnData runs).drop _
    rw [originalColumns]
    simp [a,b]
  · obtain ⟨read, added⟩ := pair.word_insert_at checked atRun
    let lead := word (before ++ [{pair.run with marks := []}])
    let trail := nextTurn pair.run after ++ word after
    have wRead : w = lead ++ trail := by
      rw [← word_drawWord_of_order order]
      simpa only [lead, trail, ends.1, ends.2, markWord, List.map_nil, List.append_nil, List.nil_append] using read
    have leadLen : lead.length = g.val := by
      rw [show lead = word (before ++ [{pair.run with marks := []}]) from rfl, columnData_through_run_length]
      simpa using cutIndex
    have take : w.take g.val = lead := by rw [← leadLen, wRead, List.take_left]
    have drop : w.drop g.val = trail := by rw [← leadLen, wRead, List.drop_left]
    rw [take, drop]
    simpa only [lead, trail, ends.1, ends.2, markWord, List.map_nil, List.append_nil, List.nil_append,
      List.append_assoc] using added

end MapFolding.RayFaceAccounting


namespace MapFolding.RayFaceAccounting

open RayMatching RayDiagram RayDiagram.IsolatedRayPair DiagramSeparator ComponentAssembly GluingCandidate

/-- Locate an old gap in the augmented traversal. The original roof
uses its first traversal copy. -/
def pairedOriginalGap {n m : Nat} (size : m = n + 2) (g p : Fin (n + 1)) : Fin (m + 1) :=
  ⟨if p.val ≤ g.val then p.val else p.val + 2, by have := p.isLt; split <;> omega⟩

/-- Locate an old junction after skipping the two added ray letters. -/
def pairedOriginalJunction {n m : Nat} (size : m = n + 2) (g : Fin (n + 1)) (j : Fin n) : Fin m :=
  ⟨if j.val < g.val then j.val else j.val + 2, by have := j.isLt; split <;> omega⟩

/-- The three copies of the highest gap in traversal order. -/
def pairedRoofCopy {n m : Nat} (size : m = n + 2) (g : Fin (n + 1)) (i : Fin 3) : Fin (m + 1) :=
  ⟨g.val + i.val, by have := g.isLt; have := i.isLt; omega⟩

set_option maxHeartbeats 800000 in
/-- Reading the other gaps and junctions after insertion gives the
same original endpoints, heights and labels. -/
theorem isolatedRayPair_retained_index_data
    {w : List Junction} {x : WordPoint w → Nat} {h : RunIndex w → Nat}
    (order : WordDrawingOrder x h) (injective : Function.Injective h) (checked : check (drawWord x h) = true)
    {g : Gap w} (highest : ∀ p : Gap w, p ≠ g → h (gapRun w p) < h (gapRun w g))
    (pair : IsolatedRayPair (drawWord x h)) (onRoof : pair.run = (gapSegment order injective g).run)
    (unmarked : pair.run.marks = [])
    {xs : WordPoint (word pair.diagram) → Nat} {hs : RunIndex (word pair.diagram) → Nat}
    (ord : WordDrawingOrder xs hs) (draw : drawWord xs hs = pair.diagram) :
    ∃ size : (word pair.diagram).length = w.length + 2,
      (∀ p : Gap w, p ≠ g → gapDatum xs hs (pairedOriginalGap size g p) = gapDatum x h p) ∧
      (∀ j : Fin w.length, (word pair.diagram).get (pairedOriginalJunction size g j) = w.get j) ∧
      let roof := gapDatum x h g
      let a := if pair.run.forward then pair.left else pair.right
      let b := if pair.run.forward then pair.right else pair.left
      gapDatum xs hs (pairedRoofCopy size g 0) = (roof.1, roof.2.1, a) ∧
      gapDatum xs hs (pairedRoofCopy size g 1) = (roof.1, a, b) ∧
      gapDatum xs hs (pairedRoofCopy size g 2) = (roof.1, b, roof.2.2) := by
  obtain ⟨columns, letters⟩ := isolatedRayPair_replace_at_gap order injective checked highest pair onRoof unmarked
  let d := columnData (drawWord x h)
  let roof := gapDatum x h g
  let a := if pair.run.forward then pair.left else pair.right
  let b := if pair.run.forward then pair.right else pair.left
  let trio := [(roof.1, roof.2.1, a), (roof.1, a, b), (roof.1, b, roof.2.2)]
  have gBound : g.val ≤ w.length := Nat.le_of_lt_succ g.isLt
  have pairLen : (markWord pair.marks).length = 2 := by
    cases dir : pair.run.forward <;> simp [markWord, IsolatedRayPair.marks, dir]
  have size : (word pair.diagram).length = w.length + 2 := by
    rw [letters]
    simp only [List.length_append, List.length_take, List.length_drop, pairLen, min_eq_left gBound]
    omega
  have dLength : d.length = w.length + 1 := by
    have data : d = _ := (Segment.all_traversalData (drawWord x h)).trans (drawWord_traversalData order)
    rw [data]
    simp
  have takeLen : (d.take g.val).length = g.val := by simp [dLength]
  have cutLen : (w.take g.val).length = g.val := by simp [min_eq_left gBound]
  have inserted : columnData (drawWord xs hs) = d.take g.val ++ trio ++ d.drop (g.val + 1) :=
    draw.symm ▸ columns
  refine ⟨size, ?_, ?_, ?_⟩
  · intro p different
    let q := pairedOriginalGap size g p
    change gapDatum xs hs q = gapDatum x h p
    have seen : (columnData (drawWord xs hs))[q.val]? = some (gapDatum xs hs q) := columnDataAtGap ord q
    have oldSeen : d[p.val]? = some (gapDatum x h p) := columnDataAtGap order p
    apply Option.some.inj
    rw [← seen, ← oldSeen, inserted]
    change (d.take g.val ++ trio ++ d.drop (g.val + 1))[q.val]? = d[p.val]?
    by_cases before : p.val < g.val
    · have same : q.val = p.val := by simp [q, pairedOriginalGap, before.le]
      rw [same, List.getElem?_append_left (by simp [takeLen, trio]; omega),
        List.getElem?_append_left (by rwa [takeLen]), List.getElem?_take_of_lt before]
    · have more : g.val < p.val := by
        have ne : p.val ≠ g.val := fun eq => different (Fin.ext eq)
        omega
      have shift : q.val = p.val + 2 := by simp [q, pairedOriginalGap, Nat.not_le_of_gt more]
      rw [shift, List.getElem?_append_right (by simp [takeLen, trio]; omega), List.getElem?_drop]
      have atP : g.val + 1 + (p.val + 2 - (g.val + 3)) = p.val := by omega
      simp only [List.length_append, takeLen]
      change d[g.val + 1 + (p.val + 2 - (g.val + 3))]? = d[p.val]?
      rw [atP]
  · intro j
    let k := pairedOriginalJunction size g j
    have someJ : w[j.val]? = some (w.get j) := by simp
    have someK : (word pair.diagram)[k.val]? = some ((word pair.diagram).get k) := by simp
    apply Option.some.inj
    have newAt := congrArg (fun l : List Junction => l[k.val]?) letters
    rw [← someJ, ← someK, newAt]
    by_cases before : j.val < g.val
    · have same : k.val = j.val := by simp [k, pairedOriginalJunction, before]
      rw [same, List.getElem?_append_left (by simp [cutLen, pairLen]; omega),
        List.getElem?_append_left (by rwa [cutLen]), List.getElem?_take_of_lt before]
    · have shift : k.val = j.val + 2 := by simp [k, pairedOriginalJunction, before]
      rw [shift, List.getElem?_append_right (by simp [cutLen, pairLen]; omega), List.getElem?_drop]
      have atJ : g.val + (j.val + 2 - (g.val + 2)) = j.val := by omega
      simp only [List.length_append, cutLen, pairLen]
      rw [atJ]
  · have copies (i : Fin 3) : gapDatum xs hs (pairedRoofCopy size g i) = trio[i.val]'i.isLt := by
      let q := pairedRoofCopy size g i
      have seen : (columnData (drawWord xs hs))[q.val]? = some (gapDatum xs hs q) := columnDataAtGap ord q
      change gapDatum xs hs q = _
      apply Option.some.inj
      rw [← seen, inserted]
      change (d.take g.val ++ trio ++ d.drop (g.val + 1))[g.val + i.val]? = _
      rw [List.getElem?_append_left (by simp [takeLen, trio]),
        List.getElem?_append_right (by rw [takeLen]; omega), takeLen, Nat.add_sub_cancel_left,
        List.getElem?_eq_getElem i.isLt]
    exact ⟨copies 0, copies 1, copies 2⟩

end MapFolding.RayFaceAccounting

namespace MapFolding.RayFaceAccounting

open RayMatching RayDiagram ComponentAssembly DiagramSeparator GluingCandidate

/-- Index the roof copies by geometric piece, independent of the
direction in which the roof is traversed. -/
def pairedGeometricRoof {n m : Nat} (size : m = n + 2) (g : Fin (n + 1))
    (forward : Bool) (i : Fin 3) : Fin (m + 1) :=
  pairedRoofCopy size g (if forward then i else i.rev)

private theorem datum_extrema {w : List Junction} {x : WordPoint w → Nat} {h : RunIndex w → Nat}
    (ord : WordDrawingOrder x h) (p : Gap w) :
    min (gapDatum x h p).2.1 (gapDatum x h p).2.2 = x (gapLeft w p) ∧
      max (gapDatum x h p).2.1 (gapDatum x h p).2.2 = x (gapRight w p) := by
  have width := ord.gaps p
  cases heading : goingRight w p.val
  · simp only [gapLeft, gapRight, heading, Bool.false_eq_true, ite_false] at width ⊢
    exact ⟨min_eq_right width.le, max_eq_left width.le⟩
  · simp only [gapLeft, gapRight, heading, ite_true] at width ⊢
    exact ⟨min_eq_left width.le, max_eq_right width.le⟩

private theorem datum_heading {w : List Junction} {x : WordPoint w → Nat} {h : RunIndex w → Nat}
    (ord : WordDrawingOrder x h) (p : Gap w) :
    (gapDatum x h p).2.1 < (gapDatum x h p).2.2 ↔ goingRight w p.val = true := by
  have width := ord.gaps p
  cases heading : goingRight w p.val <;>
    simp only [gapLeft, gapRight, heading, Bool.false_eq_true, ite_false, ite_true] at width ⊢
  · exact ⟨fun before => (width.not_gt before).elim, False.elim⟩
  · exact ⟨fun _ => trivial, fun _ => width⟩

/-- The roof copies cover exactly the three subintervals cut from
the original roof, all at the original roof height. -/
theorem paired_geometric_roof_intervals {w v : List Junction}
    {x : WordPoint w → Nat} {h : RunIndex w → Nat} {xs : WordPoint v → Nat} {hs : RunIndex v → Nat}
    (order : WordDrawingOrder x h) (ord : WordDrawingOrder xs hs) (inj : Function.Injective hs)
    (size : v.length = w.length + 2) {g : Gap w} {left right : Nat} (apart : left < right) (forward : Bool) :
    let old := gapDatum x h g
    let a := if forward then left else right
    let b := if forward then right else left
    gapDatum xs hs (pairedRoofCopy size g 0) = (old.1,old.2.1,a) →
    gapDatum xs hs (pairedRoofCopy size g 1) = (old.1,a,b) →
    gapDatum xs hs (pairedRoofCopy size g 2) = (old.1,b,old.2.2) →
    let bounds : Fin 4 → Nat := ![x (gapLeft w g), left, right, x (gapRight w g)]
    x (gapLeft w g) < left ∧ right < x (gapRight w g) ∧
      ∀ i : Fin 3, let p := pairedGeometricRoof size g forward i
        xs (gapLeft v p) = bounds i.castSucc ∧ xs (gapRight v p) = bounds i.succ ∧
        hs (gapRun v p) = h (gapRun w g) ∧ twoCutIndex xs left right p = i := by
  dsimp only
  intro first mid last
  let p₀ := pairedRoofCopy size g 0
  let p₁ := pairedRoofCopy size g 1
  let p₂ := pairedRoofCopy size g 2
  let old := gapDatum x h g
  have heights₀ : hs (gapRun v p₀) = h (gapRun w g) := congrArg Prod.fst first
  have heights₁ : hs (gapRun v p₁) = h (gapRun w g) := congrArg Prod.fst mid
  have heights₂ : hs (gapRun v p₂) = h (gapRun w g) := congrArg Prod.fst last
  have headings (p q : Gap v) (same : hs (gapRun v p) = hs (gapRun v q)) :
      goingRight v p.val = goingRight v q.val := by
    have runs := congrArg Fin.val (inj same)
    change runNumber v p.val = runNumber v q.val at runs
    change (runNumber v p.val % 2 == 0) = (runNumber v q.val % 2 == 0)
    rw [runs]
  have midHeading : goingRight v p₁.val = forward := by
    have order := datum_heading ord p₁
    rw [mid] at order
    cases forward
    · exact Bool.eq_false_iff.mpr (fun h => apart.not_gt (order.mpr h))
    · exact order.mp apart
  have firstHeading := (headings p₀ p₁ (heights₀.trans heights₁.symm)).trans midHeading
  have lastHeading := (headings p₂ p₁ (heights₂.trans heights₁.symm)).trans midHeading
  have width₀ := datum_heading ord p₀
  have width₁ := datum_heading ord p₁
  have width₂ := datum_heading ord p₂
  have bounds₀ := datum_extrema ord p₀
  have bounds₁ := datum_extrema ord p₁
  have bounds₂ := datum_extrema ord p₂
  have extents := datum_extrema order g
  rw [firstHeading, first] at width₀
  rw [midHeading, mid] at width₁
  rw [lastHeading, last] at width₂
  rw [first] at bounds₀
  rw [mid] at bounds₁
  rw [last] at bounds₂
  have endsUnequal (p : Gap v) : (gapDatum xs hs p).2.1 ≠ (gapDatum xs hs p).2.2 := by
    have wide := ord.gaps p
    obtain ⟨low, high⟩ := datum_extrema ord p
    omega
  have firstNe := endsUnequal p₀
  have lastNe := endsUnequal p₂
  rw [first] at firstNe
  rw [last] at lastNe
  have finish {dir : Bool}
      (near : x (gapLeft w g) < left)
      (copies : ∀ i : Fin 3,
        let p := pairedGeometricRoof size g dir i
        xs (gapLeft v p) = (![x (gapLeft w g), left, right, x (gapRight w g)] : Fin 4 → Nat) i.castSucc ∧
        xs (gapRight v p) = (![x (gapLeft w g), left, right, x (gapRight w g)] : Fin 4 → Nat) i.succ ∧
        hs (gapRun v p) = h (gapRun w g)) :
      ∀ i : Fin 3, let p := pairedGeometricRoof size g dir i
        xs (gapLeft v p) = (![x (gapLeft w g), left, right, x (gapRight w g)] : Fin 4 → Nat) i.castSucc ∧
        xs (gapRight v p) = (![x (gapLeft w g), left, right, x (gapRight w g)] : Fin 4 → Nat) i.succ ∧
        hs (gapRun v p) = h (gapRun w g) ∧ twoCutIndex xs left right p = i := by
    intro i
    obtain ⟨lo, hi, height⟩ := copies i
    refine ⟨lo, hi, height, ?_⟩
    unfold twoCutIndex rightBlock
    simp only [decide_eq_true_eq]
    rw [lo]
    fin_cases i
    · have less : ¬ right ≤ x (gapLeft w g) := (near.trans apart).not_ge
      change (if right ≤ x (gapLeft w g) then (2 : Fin 3)
        else if left ≤ x (gapLeft w g) then 1 else 0) = 0
      simp [less, near.not_ge]
    · change (if right ≤ left then (2 : Fin 3) else if left ≤ left then 1 else 0) = 1
      simp [apart.not_ge]
    · change (if right ≤ right then (2 : Fin 3) else if left ≤ right then 1 else 0) = 2
      simp
  cases forward
  · simp only [Bool.false_eq_true, ite_false, iff_false] at width₀ width₂ firstNe lastNe bounds₀ bounds₁ bounds₂
    have near : x (gapLeft w g) < left := by omega
    have far : right < x (gapRight w g) := by omega
    refine ⟨near, far, finish near ?_⟩
    intro i
    fin_cases i
    · change xs (gapLeft v p₂) = x (gapLeft w g) ∧ xs (gapRight v p₂) = left ∧ _
      exact ⟨by omega, by omega, heights₂⟩
    · change xs (gapLeft v p₁) = left ∧ xs (gapRight v p₁) = right ∧ _
      exact ⟨by omega, by omega, heights₁⟩
    · change xs (gapLeft v p₀) = right ∧ xs (gapRight v p₀) = x (gapRight w g) ∧ _
      exact ⟨by omega, by omega, heights₀⟩
  · simp only [ite_true, iff_true] at width₀ width₂ firstNe lastNe bounds₀ bounds₁ bounds₂
    have near : x (gapLeft w g) < left := by omega
    have far : right < x (gapRight w g) := by omega
    refine ⟨near, far, finish near ?_⟩
    intro i
    fin_cases i
    · change xs (gapLeft v p₀) = x (gapLeft w g) ∧ xs (gapRight v p₀) = left ∧ _
      exact ⟨by omega, by omega, heights₀⟩
    · change xs (gapLeft v p₁) = left ∧ xs (gapRight v p₁) = right ∧ _
      exact ⟨by omega, by omega, heights₁⟩
    · change xs (gapLeft v p₂) = right ∧ xs (gapRight v p₂) = x (gapRight w g) ∧ _
      exact ⟨by omega, by omega, heights₂⟩

end MapFolding.RayFaceAccounting
