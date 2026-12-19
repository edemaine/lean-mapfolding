import MapFolding.CeilingComponents

/-! The geometry of a four-gap overlap component with a covered ceiling
and a visible ray. -/

namespace MapFolding.ComponentAssembly

open GluingCandidate RayDiagram RayDiagram.Segment RayFaceAccounting

variable {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
variable {first : Bool} (blocks : Blocks first x) {i : Fin (blocks.boundaries + 1)}

/-- The two rays beneath the ceiling share a middle gap. All four gaps
in the component are the ceiling and the three gaps along that run. -/
structure CoveredFourGapChain (g : Gap word) (j k : Fin word.length) where
  leftVisible : VisibleToGap x height j g
  rightVisible : VisibleToGap x height k g
  leftBeforeRight : x (markerPoint j) < x (markerPoint k)
  opposite : word.get j ≠ word.get k
  middle : rightTunnelColumn word j = leftTunnelColumn word k
  columns : blocks.columns i = {leftTunnelColumn word j, rightTunnelColumn word j,
    rightTunnelColumn word k, g}
  leftExtent : x (gapLeft word (leftTunnelColumn word j)) ≤ x (gapLeft word g)
  rightExtent : x (gapRight word g) ≤ x (gapRight word (rightTunnelColumn word k))

/-- A covered ceiling with a visible ray in a component of at most four
gaps forces a chain of three lower gaps and two opposite rays. -/
theorem Blocks.exists_covered_four_gap_chain (order : WordDrawingOrder x height)
    (injective : Function.Injective height)
    (stations : ∀ {p q}, IsStation word p → x p = x q → p = q)
    (checked : check (drawWord x height) = true) (small : (blocks.columns i).card ≤ 4)
    {g : Gap word} (mem : g ∈ blocks.columns i) (covered : GapCovered x height g)
    (visible : ∃ j, VisibleToGap x height j g) :
    ∃ j k, Nonempty (CoveredFourGapChain (height := height) blocks (i := i) g j k) := by
  obtain ⟨j, k, seesJ, seesK, before, opposite, ⟨contacts⟩⟩ :=
    exists_opposite_consecutive_ceiling_contacts order injective stations checked covered visible
  let a := leftTunnelColumn word j
  let b := rightTunnelColumn word j
  let b' := leftTunnelColumn word k
  let c := rightTunnelColumn word k
  let p := x (markerPoint j)
  let q := x (markerPoint k)
  have insideJ : x (gapLeft word g) < p ∧ p < x (gapRight word g) := seesJ.2.1
  have insideK : x (gapLeft word g) < q ∧ q < x (gapRight word g) := seesK.2.1
  have pq : p < q := before
  obtain ⟨endJ, startJ⟩ := adjacent_ray_gaps j seesJ.1
  obtain ⟨endK, startK⟩ := adjacent_ray_gaps k seesK.1
  have ar : x (gapRight word a) = p := congrArg x endJ
  have bl : x (gapLeft word b) = p := congrArg x startJ
  have b'r : x (gapRight word b') = q := congrArg x endK
  have cl : x (gapLeft word c) = q := congrArg x startK
  have br : x (gapRight word b) ≤ q := by
    have bounds := span_bounds contacts.middleLeftPort
    rw [(spans_ofBelowHeight contacts.middle.val).2, contacts.middleEnd] at bounds
    exact bounds.2
  have b'l : p ≤ x (gapLeft word b') := by
    have bounds := span_bounds contacts.middleRightPort
    rw [(spans_ofBelowHeight contacts.middle.val).1, contacts.middleStart] at bounds
    exact bounds.1
  have aw := order.gaps a
  have bw := order.gaps b
  have b'w := order.gaps b'
  have cw := order.gaps c
  have member {s : Gap word} (h : GapOverlap x g s) : s ∈ blocks.columns i :=
    blocks.mem_columns.mpr ((blocks.mem_columns.mp mem).trans (blocks.overlaps h))
  have am : a ∈ blocks.columns i := member (by unfold GapOverlap; omega)
  have bm : b ∈ blocks.columns i := member (by unfold GapOverlap; omega)
  have b'm : b' ∈ blocks.columns i := member (by unfold GapOverlap; omega)
  have cm : c ∈ blocks.columns i := member (by unfold GapOverlap; omega)
  have ab : a ≠ b := by
    intro same
    rw [same] at ar
    omega
  have ac : a ≠ c := by
    intro same
    rw [same] at ar
    omega
  have bc : b ≠ c := by
    intro same
    rw [same] at bl
    omega
  have ag : a ≠ g := by
    intro same
    rw [same] at ar
    omega
  have bg : b ≠ g := by
    intro same
    rw [same] at bl
    omega
  have cg : c ≠ g := by
    intro same
    rw [same] at cl
    omega
  let four : Finset (Gap word) := {a, b, c, g}
  have card : four.card = 4 := by
    simp [four, Finset.card_insert_of_notMem, ab, ac, bc, ag, bg, cg]
  have subset : four ⊆ blocks.columns i := by
    intro s hs
    simp only [four, Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl
    exacts [am, bm, cm, mem]
  have all : blocks.columns i = four :=
    (Finset.eq_of_subset_of_card_le subset (card.symm ▸ small)).symm
  have cases_of_mem {s : Gap word} (h : s ∈ blocks.columns i) : s = a ∨ s = b ∨ s = c ∨ s = g := by
    simpa only [all, four, Finset.mem_insert, Finset.mem_singleton] using h
  have middle : b = b' := by
    rcases cases_of_mem b'm with eq | eq | eq | eq
    · rw [eq] at b'r
      omega
    · exact eq.symm
    · rw [eq] at b'r
      omega
    · rw [eq] at b'r
      omega
  have leftExtent : x (gapLeft word a) ≤ x (gapLeft word g) := by
    have gw := order.gaps g
    obtain ⟨s, low, lo, hi⟩ := exists_lower_gap_covering order injective covered le_rfl gw
    have sm : s ∈ blocks.columns i := member (by unfold GapOverlap; omega)
    rcases cases_of_mem sm with eq | eq | eq | eq
    · rwa [eq] at lo
    · rw [eq] at lo
      omega
    · rw [eq] at lo
      omega
    · rw [eq] at low
      exact (lt_irrefl _ low).elim
  have rightExtent : x (gapRight word g) ≤ x (gapRight word c) := by
    have gw := order.gaps g
    obtain ⟨s, low, lo, hi⟩ := exists_lower_gap_covering order injective covered
      (t := x (gapRight word g) - 1) (by omega) (by omega)
    have sm : s ∈ blocks.columns i := member (by unfold GapOverlap; omega)
    rcases cases_of_mem sm with eq | eq | eq | eq
    · rw [eq] at hi
      omega
    · rw [eq] at hi
      omega
    · rw [eq] at hi
      omega
    · rw [eq] at low
      exact (lt_irrefl _ low).elim
  exact ⟨j, k, ⟨seesJ, seesK, before, opposite, middle, all, leftExtent, rightExtent⟩⟩

private theorem gap_endpoint_parities (a : Gap word) :
    (gapLeft word a).val % 2 ≠ (gapRight word a).val % 2 := by
  cases direction : goingRight word a.val <;>
    simp [gapLeft, gapRight, direction] <;> omega

/-- The external rays entering a covered four-gap component at its
left and right ends lie on opposite folded sides. -/
theorem CoveredFourGapChain.opposite_interface_sides
    {g : Gap word} {j k : Fin word.length}
    (chain : CoveredFourGapChain (height := height) blocks (i := i) g j k)
    (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (stations : ∀ {p q}, IsStation word p → x p = x q → p = q)
    (checked : check (drawWord x height) = true)
    {u v : Fin word.length} (uCross : blocks.index u.castSucc ≠ blocks.index u.succ)
    (vCross : blocks.index v.castSucc ≠ blocks.index v.succ)
    (uAt : blocks.index (rightTunnelColumn word u) = i)
    (vAt : blocks.index (leftTunnelColumn word v) = i) :
    u.val % 2 ≠ v.val % 2 := by
  let a := leftTunnelColumn word j
  let b := rightTunnelColumn word j
  let c := rightTunnelColumn word k
  obtain ⟨aj, jb⟩ := adjacent_ray_gaps j chain.leftVisible.1
  obtain ⟨bk, kc⟩ := adjacent_ray_gaps k chain.rightVisible.1
  rw [← chain.middle] at bk
  have leftBounds {s : Gap word} (sm : s ∈ blocks.columns i) :
      x (gapLeft word a) ≤ x (gapLeft word s) := by
    simp only [chain.columns, Finset.mem_insert, Finset.mem_singleton] at sm
    rcases sm with rfl | rfl | rfl | rfl
    · exact le_rfl
    · exact (order.gaps a).le.trans_eq (congrArg x (aj.trans jb.symm))
    · exact (order.gaps a).le.trans ((congrArg x aj).trans_le
        (chain.leftBeforeRight.le.trans_eq (congrArg x kc.symm)))
    · exact chain.leftExtent
  have rightBounds {s : Gap word} (sm : s ∈ blocks.columns i) :
      x (gapRight word s) ≤ x (gapRight word c) := by
    simp only [chain.columns, Finset.mem_insert, Finset.mem_singleton] at sm
    rcases sm with rfl | rfl | rfl | rfl
    · exact (congrArg x aj).trans_le (chain.leftBeforeRight.le.trans
        ((congrArg x kc.symm).trans_le (order.gaps c).le))
    · exact (congrArg x (bk.trans kc.symm)).trans_le (order.gaps c).le
    · exact le_rfl
    · exact chain.rightExtent
  have aMem : a ∈ blocks.columns i := by simp [a, chain.columns]
  have cMem : c ∈ blocks.columns i := by simp [c, chain.columns]
  obtain ⟨uRay, _, ui, uLeft, uRight, _⟩ := blocks.atBoundary u uCross
  obtain ⟨vRay, _, vi, vLeft, vRight, _⟩ := blocks.atBoundary v vCross
  have uBefore : blocks.index (leftTunnelColumn word u) < blocks.index a := by
    rw [← blocks.mem_columns.mp aMem, ← uAt, uLeft, uRight]
    exact Nat.lt_succ_self _
  have vAfter : blocks.index c < blocks.index (rightTunnelColumn word v) := by
    rw [← blocks.mem_columns.mp cMem, ← vAt, vLeft, vRight]
    exact Nat.lt_succ_self _
  obtain ⟨ul, ur⟩ := adjacent_ray_gaps u uRay
  obtain ⟨vl, vr⟩ := adjacent_ray_gaps v vRay
  have atU : x (markerPoint u) = x (gapLeft word a) := by
    refine le_antisymm ((congrArg x ul.symm).trans_le (blocks.geometricOrder uBefore)) ?_
    exact (leftBounds (blocks.mem_columns.mpr uAt.symm)).trans_eq (congrArg x ur)
  have atV : x (markerPoint v) = x (gapRight word c) := by
    refine le_antisymm ?_ ((blocks.geometricOrder vAfter).trans_eq (congrArg x vr))
    exact (congrArg x vl.symm).trans_le (rightBounds (blocks.mem_columns.mpr vAt.symm))
  have parityU := RayStationStack.coincident_point_parity order injective stations checked atU
  have parityV := RayStationStack.coincident_point_parity order injective stations checked atV
  have flipA := gap_endpoint_parities a
  have flipB := gap_endpoint_parities b
  have flipC := gap_endpoint_parities c
  change (u.val + 1) % 2 = (gapLeft word a).val % 2 at parityU
  change (v.val + 1) % 2 = (gapRight word c).val % 2 at parityV
  rw [aj] at flipA
  rw [jb, bk] at flipB
  rw [kc] at flipC
  omega

/-- In traversal order, the lower gaps are consecutive and separated
by the two oppositely labeled rays. -/
theorem CoveredFourGapChain.consecutive_word_rays
    {g : Gap word} {j k : Fin word.length}
    (chain : CoveredFourGapChain (height := height) blocks (i := i) g j k) :
    ∃ r s : Fin word.length, r.succ = s.castSucc ∧
      (word.get r).switchWalls = true ∧ (word.get s).switchWalls = true ∧
      word.get r ≠ word.get s ∧ blocks.columns i = {r.castSucc, r.succ, s.succ, g} := by
  have same := chain.middle
  have cols := chain.columns
  have diff : j ≠ k := fun eq => chain.opposite (congrArg word.get eq)
  cases jDir : goingRight word j.val <;> cases kDir : goingRight word k.val <;>
    simp only [leftTunnelColumn, rightTunnelColumn, jDir, kDir, Bool.false_eq_true, ↓reduceIte]
      at same cols
  · refine ⟨k, j, same.symm, chain.rightVisible.1, chain.leftVisible.1, chain.opposite.symm, ?_⟩
    rw [cols, same]
    ext z
    simp only [Finset.mem_insert, Finset.mem_singleton]
    tauto
  · exact (diff (Fin.ext (congrArg (fun a : Gap word => a.val) same))).elim
  · exact (diff (Fin.ext (Nat.succ.inj (congrArg (fun a : Gap word => a.val) same)))).elim
  · exact ⟨j, k, same, chain.leftVisible.1, chain.rightVisible.1, chain.opposite, cols⟩

/-- Opposite rays at consecutive cuts force a monotone wall order
on their three tunnels. -/
theorem monotone_tunnels_of_consecutive_opposite_rays
    {r s : Fin word.length} (consecutive : r.succ = s.castSucc)
    (rayR : (word.get r).switchWalls = true) (rayS : (word.get s).switchWalls = true)
    (opposite : word.get r ≠ word.get s) (interval : Gap word → Nat × Nat)
    (stepR : TunnelStep (word.get r) (tunnelPhase first word.get r.castSucc)
      (interval r.castSucc) (interval r.succ))
    (stepS : TunnelStep (word.get s) (tunnelPhase first word.get s.castSucc)
      (interval s.castSucc) (interval s.succ)) :
    (BelowTunnel (interval r.castSucc) (interval r.succ) ∧
      BelowTunnel (interval r.succ) (interval s.succ)) ∨
    (BelowTunnel (interval s.succ) (interval r.succ) ∧
      BelowTunnel (interval r.succ) (interval r.castSucc)) := by
  rw [← consecutive, tunnelPhase_succ, rayR, Bool.xor_true] at stepS
  cases kindR : word.get r <;> cases kindS : word.get s <;>
    simp_all only [Junction.switchWalls, Bool.false_eq_true, not_true_eq_false,
      reduceCtorEq, ne_eq]
  all_goals
    cases phase : tunnelPhase first word.get r.castSucc <;>
      simp [TunnelStep, phase] at stepR stepS <;> tauto

end MapFolding.ComponentAssembly
