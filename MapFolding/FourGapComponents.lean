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
theorem CoveredFourGapChain.consecutive_visible_word_rays
    {g : Gap word} {j k : Fin word.length}
    (chain : CoveredFourGapChain (height := height) blocks (i := i) g j k) :
    ∃ r s : Fin word.length, r.succ = s.castSucc ∧
      VisibleToGap x height r g ∧ VisibleToGap x height s g ∧
      word.get r ≠ word.get s ∧ blocks.columns i = {r.castSucc, r.succ, s.succ, g} := by
  have same := chain.middle
  have cols := chain.columns
  have diff : j ≠ k := fun eq => chain.opposite (congrArg word.get eq)
  cases jDir : goingRight word j.val <;> cases kDir : goingRight word k.val <;>
    simp only [leftTunnelColumn, rightTunnelColumn, jDir, kDir, Bool.false_eq_true, ↓reduceIte]
      at same cols
  · refine ⟨k, j, same.symm, chain.rightVisible, chain.leftVisible, chain.opposite.symm, ?_⟩
    rw [cols, same]
    ext z
    simp only [Finset.mem_insert, Finset.mem_singleton]
    tauto
  · exact (diff (Fin.ext (congrArg (fun a : Gap word => a.val) same))).elim
  · exact (diff (Fin.ext (Nat.succ.inj (congrArg (fun a : Gap word => a.val) same)))).elim
  · exact ⟨j, k, same, chain.leftVisible, chain.rightVisible, chain.opposite, cols⟩

/-- The consecutive lower rays are opposite wall switches. -/
theorem CoveredFourGapChain.consecutive_word_rays
    {g : Gap word} {j k : Fin word.length}
    (chain : CoveredFourGapChain (height := height) blocks (i := i) g j k) :
    ∃ r s : Fin word.length, r.succ = s.castSucc ∧
      (word.get r).switchWalls = true ∧ (word.get s).switchWalls = true ∧
      word.get r ≠ word.get s ∧ blocks.columns i = {r.castSucc, r.succ, s.succ, g} := by
  obtain ⟨r, s, adjacent, rVisible, sVisible, opposite, columns⟩ :=
    chain.consecutive_visible_word_rays blocks
  exact ⟨r, s, adjacent, rVisible.1, sVisible.1, opposite, columns⟩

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

/-- A retained cut in the four-gap chain is a lower ray or joins its
ceiling to one end of the lower run. -/
theorem four_gap_retained_cut_shapes {r s t : Fin word.length} {g : Gap word}
    (adjacent : r.succ = s.castSucc) (columns : blocks.columns i = {r.castSucc, r.succ, s.succ, g})
    (kept : TunnelInsertion.RetainedCut (blocks.columns i) t) :
    t = r ∨ t = s ∨ (t.castSucc = g ∧ t.succ = r.castSucc) ∨
      (t.castSucc = s.succ ∧ t.succ = g) := by
  have next : r.val + 1 = s.val := congrArg Fin.val adjacent
  have ends : t.castSucc ≠ t.succ := by
    intro eq
    have impossible : t.val = t.val + 1 := congrArg Fin.val eq
    omega
  have ⟨left, right⟩ := kept
  simp only [columns, Finset.mem_insert, Finset.mem_singleton] at left right
  rcases left with l | l | l | l
  · exact Or.inl (Fin.castSucc_inj.mp l)
  · exact Or.inr (Or.inl (Fin.castSucc_inj.mp (l.trans adjacent)))
  · refine Or.inr (Or.inr (Or.inr ⟨l, ?_⟩))
    rcases right with h | h | h | h
    · have a : t.val = s.val + 1 := congrArg Fin.val l
      have b : t.val + 1 = r.val := congrArg Fin.val h
      omega
    · have a : t.val = s.val + 1 := congrArg Fin.val l
      have b : t.val + 1 = r.val + 1 := congrArg Fin.val h
      omega
    · exact (ends (l.trans h.symm)).elim
    · exact h
  · rcases right with h | h | h | h
    · exact Or.inr (Or.inr (Or.inl ⟨l, h⟩))
    · exact Or.inl (Fin.succ_inj.mp h)
    · exact Or.inr (Or.inl (Fin.succ_inj.mp h))
    · exact (ends (l.trans h.symm)).elim

private theorem same_side_cut_shapes {r s u v : Fin word.length} {g : Gap word}
    (adjacent : r.succ = s.castSucc) (columns : blocks.columns i = {r.castSucc, r.succ, s.succ, g})
    (uKept : TunnelInsertion.RetainedCut (blocks.columns i) u)
    (vKept : TunnelInsertion.RetainedCut (blocks.columns i) v)
    (before : u.val < v.val) (side : u.val % 2 = v.val % 2) :
    (u.castSucc = g ∧ u.succ = r.castSucc ∧ v = s) ∨
      (u = r ∧ v.castSucc = s.succ ∧ v.succ = g) := by
  have next : r.val + 1 = s.val := congrArg Fin.val adjacent
  have leftPos {t : Fin word.length} (h : t.succ = r.castSucc) : t.val + 1 = r.val :=
    congrArg Fin.val h
  have rightPos {t : Fin word.length} (h : t.castSucc = s.succ) : t.val = s.val + 1 :=
    congrArg Fin.val h
  rcases four_gap_retained_cut_shapes blocks adjacent columns uKept with rfl | rfl | ⟨ul, ur⟩ | ⟨ul, ur⟩ <;>
    rcases four_gap_retained_cut_shapes blocks adjacent columns vKept with rfl | rfl | ⟨vl, vr⟩ | ⟨vl, vr⟩
  all_goals
    first
    | exact Or.inl ⟨ul, ur, rfl⟩
    | exact Or.inr ⟨rfl, vl, vr⟩
    | try have uLeft := leftPos ur
      try have vLeft := leftPos vr
      try have uRight := rightPos ul
      try have vRight := rightPos vl
      omega

private theorem external_port_shape {r s u : Fin word.length} {g p : Gap word}
    (adjacent : r.succ = s.castSucc) (columns : blocks.columns i = {r.castSucc, r.succ, s.succ, g})
    (cross : blocks.index u.castSucc ≠ blocks.index u.succ)
    (port : p = u.castSucc ∨ p = u.succ) (mem : p ∈ blocks.columns i) :
    p = g ∨ (p = r.castSucc ∧ u.succ = r.castSucc) ∨
      (p = s.succ ∧ u.castSucc = s.succ) := by
  have rKept : TunnelInsertion.RetainedCut (blocks.columns i) r := by
    exact ⟨by simp [columns], by simp [columns]⟩
  have sKept : TunnelInsertion.RetainedCut (blocks.columns i) s := by
    exact ⟨by simp [← adjacent, columns], by simp [columns]⟩
  have noCut {t : Fin word.length} (kept : TunnelInsertion.RetainedCut (blocks.columns i) t) :
      u ≠ t := fun eq =>
    cross (eq ▸ (blocks.mem_columns.mp kept.1).symm.trans (blocks.mem_columns.mp kept.2))
  simp only [columns, Finset.mem_insert, Finset.mem_singleton] at mem
  rcases mem with rfl | rfl | rfl | rfl
  · exact Or.inr (Or.inl ⟨rfl, (port.resolve_left fun eq =>
      noCut rKept (Fin.castSucc_inj.mp eq.symm)).symm⟩)
  · rcases port with left | right
    · exact (noCut sKept (Fin.castSucc_inj.mp (left.symm.trans adjacent))).elim
    · exact (noCut rKept (Fin.succ_inj.mp right.symm)).elim
  · exact Or.inr (Or.inr ⟨rfl, (port.resolve_right fun eq =>
      noCut sKept (Fin.succ_inj.mp eq.symm)).symm⟩)
  · exact Or.inl rfl

private theorem opposite_ray_at_left_port {r s u t : Fin word.length} {g : Gap word}
    (adjacent : r.succ = s.castSucc) (columns : blocks.columns i = {r.castSucc, r.succ, s.succ, g})
    (port : u.succ = r.castSucc) (kept : TunnelInsertion.RetainedCut (blocks.columns i) t)
    (ne : u ≠ t) (side : t.val % 2 = u.val % 2) : t = s := by
  have next : r.val + 1 = s.val := congrArg Fin.val adjacent
  have uPos : u.val + 1 = r.val := congrArg Fin.val port
  rcases four_gap_retained_cut_shapes blocks adjacent columns kept with rfl | rfl | ⟨_, right⟩ | ⟨left, _⟩
  · omega
  · rfl
  · exact (ne (Fin.succ_inj.mp (port.trans right.symm))).elim
  · have tPos : t.val = s.val + 1 := congrArg Fin.val left
    omega

private theorem opposite_ray_at_right_port {r s u t : Fin word.length} {g : Gap word}
    (adjacent : r.succ = s.castSucc) (columns : blocks.columns i = {r.castSucc, r.succ, s.succ, g})
    (port : u.castSucc = s.succ) (kept : TunnelInsertion.RetainedCut (blocks.columns i) t)
    (ne : u ≠ t) (side : t.val % 2 = u.val % 2) : t = r := by
  have next : r.val + 1 = s.val := congrArg Fin.val adjacent
  have uPos : u.val = s.val + 1 := congrArg Fin.val port
  rcases four_gap_retained_cut_shapes blocks adjacent columns kept with rfl | rfl | ⟨_, right⟩ | ⟨left, _⟩
  · rfl
  · omega
  · have tPos : t.val + 1 = r.val := congrArg Fin.val right
    omega
  · exact (ne (Fin.castSucc_inj.mp (port.trans left.symm))).elim

open StackAssembly TunnelInsertion TunnelWallOrder

private theorem wall_bounds (coord : Wall word.length → Nat)
    (ordered : ∀ a, coord (false, a) < coord (true, a)) (a : Gap word) (b : Bool) :
    coord (false, a) ≤ coord (b, a) ∧ coord (b, a) ≤ coord (true, a) := by
  cases b
  · exact ⟨le_rfl, (ordered a).le⟩
  · exact ⟨(ordered a).le, le_rfl⟩

private theorem no_alternates_of_bands {a b c d : Nat}
    (aOutside : (a ≤ c ∧ a ≤ d) ∨ (c ≤ a ∧ d ≤ a))
    (bOutside : (b ≤ c ∧ b ≤ d) ∨ (c ≤ b ∧ d ≤ b)) : ¬ Alternates a b c d := by
  unfold Alternates
  omega

private theorem link_avoids_walls {a b c : Nat}
    (outside : (c ≤ a ∧ c ≤ b) ∨ (a ≤ c ∧ b ≤ c)) : ¬ BetweenWalls a b c := by
  unfold BetweenWalls
  omega

private theorem alternates_flip {a b c d : Nat} : Alternates a b c d ↔ Alternates d c a b := by
  unfold Alternates
  rw [min_comm d c, max_comm d c]
  exact or_comm

/-- Three lower tunnels under one ceiling admit a local order if each
nonterminal outside tunnel lies wholly to one side of the other two.
The outside walls of a terminal tunnel participate in no other cut. -/
theorem Blocks.exists_local_wall_order_of_four_gap_coordinates
    {g : Gap word} {r s : Fin word.length}
    (adjacent : r.succ = s.castSucc) (columns : blocks.columns i = {r.castSucc, r.succ, s.succ, g})
    (coord : Wall word.length → Nat) (inj : Set.InjOn coord {p | p.2 ∈ blocks.columns i})
    (ordered : ∀ p, coord (false, p) < coord (true, p))
    (laminar : ∀ {p q}, p ∈ blocks.columns i → q ∈ blocks.columns i → p ≠ q →
      LaminarTunnels (coordinateInterval coord p) (coordinateInterval coord q))
    (step : ∀ t, RetainedCut (blocks.columns i) t →
      TunnelStep (word.get t) (tunnelPhase first word.get t.castSucc)
        (coordinateInterval coord t.castSucc) (coordinateInterval coord t.succ))
    (contains : ∀ {p q}, p ∈ blocks.columns i → q ∈ blocks.columns i → GapOverlap x p q →
      height (gapRun word p) < height (gapRun word q) →
      InsideTunnel (coordinateInterval coord p) (coordinateInterval coord q))
    (ag : InsideTunnel (coordinateInterval coord r.castSucc) (coordinateInterval coord g))
    (bg : InsideTunnel (coordinateInterval coord r.succ) (coordinateInterval coord g))
    (cg : InsideTunnel (coordinateInterval coord s.succ) (coordinateInterval coord g))
    (aExtreme : 0 < r.val →
      let t := coordinateInterval coord
      (BelowTunnel (t r.castSucc) (t r.succ) ∧ BelowTunnel (t r.castSucc) (t s.succ)) ∨
      (BelowTunnel (t r.succ) (t r.castSucc) ∧ BelowTunnel (t s.succ) (t r.castSucc)))
    (cExtreme : s.val + 1 < word.length →
      let t := coordinateInterval coord
      (BelowTunnel (t s.succ) (t r.castSucc) ∧ BelowTunnel (t s.succ) (t r.succ)) ∨
      (BelowTunnel (t r.castSucc) (t s.succ) ∧ BelowTunnel (t r.succ) (t s.succ))) :
    Nonempty (blocks.LocalWallOrder height i) := by
  let interval := coordinateInterval coord
  have atB := adjacent.symm
  have wallLt {p q : Gap word} (below : BelowTunnel (interval p) (interval q)) (d e : Bool) :
      coord (d, p) < coord (e, q) :=
    (wall_bounds coord ordered p d).2.trans_lt (below.trans_le (wall_bounds coord ordered q e).1)
  have around {p : Gap word} (inside : InsideTunnel (interval p) (interval g)) (d : Bool) :
      coord (false, g) ≤ coord (d, p) ∧ coord (d, p) ≤ coord (true, g) :=
    ⟨inside.1.le.trans (wall_bounds coord ordered p d).1,
      (wall_bounds coord ordered p d).2.trans inside.2.le⟩
  have turnRay {p q t : Gap word}
      (pInside : InsideTunnel (interval p) (interval g)) (qInside : InsideTunnel (interval q) (interval g))
      (apart : (BelowTunnel (interval t) (interval p) ∧ BelowTunnel (interval t) (interval q)) ∨
        (BelowTunnel (interval p) (interval t) ∧ BelowTunnel (interval q) (interval t)))
      (α β γ δ : Bool) :
      ¬ Alternates (coord (α, g)) (coord (β, t)) (coord (γ, p)) (coord (δ, q)) := by
    apply no_alternates_of_bands
    · cases α
      · exact Or.inl ⟨(around pInside γ).1, (around qInside δ).1⟩
      · exact Or.inr ⟨(around pInside γ).2, (around qInside δ).2⟩
    · rcases apart with ⟨tp, tq⟩ | ⟨pt, qt⟩
      · exact Or.inl ⟨(wallLt tp β γ).le, (wallLt tq β δ).le⟩
      · exact Or.inr ⟨(wallLt pt γ β).le, (wallLt qt δ β).le⟩
  have linksInOrder (u v : Fin word.length)
      (uKept : RetainedCut (blocks.columns i) u) (vKept : RetainedCut (blocks.columns i) v)
      (before : u.val < v.val) (side : u.val % 2 = v.val % 2) (d e : Bool) :
      ¬ linkCrosses coord (link word.get u d) (link word.get v e) := by
    rcases same_side_cut_shapes blocks adjacent columns uKept vKept before side with
      ⟨ul, ur, rfl⟩ | ⟨rfl, vl, vr⟩
    · simp only [linkCrosses, link, ul, ur, atB]
      apply turnRay bg cg
      have pos : u.val + 1 = r.val := congrArg Fin.val ur
      exact aExtreme (by omega)
    · simp only [linkCrosses, link, vl, vr]
      intro crosses
      refine turnRay ag bg ?_ _ _ _ _ (alternates_flip.mp crosses)
      have pos : v.val = s.val + 1 := congrArg Fin.val vl
      exact cExtreme (by have := v.isLt; omega)
  let localOrder : PartialWallOrder first word.get (blocks.columns i) := {
    coord := coord
    distinct := inj
    ordered := fun p _ => ordered p
    laminar := laminar
    step := step
    links := by
      intro u v uKept vKept ne side d e
      rcases lt_or_gt_of_ne (Fin.val_injective.ne ne) with before | after
      · exact linksInOrder u v uKept vKept before side d e
      · exact fun crosses => linksInOrder v u vKept uKept after side.symm e d (Or.symm crosses)
  }
  refine ⟨⟨localOrder, contains, ?_⟩⟩
  intro u uCross p port mem d t kept side e
  have ne : u ≠ t := fun eq =>
    uCross (eq ▸ (blocks.mem_columns.mp kept.1).symm.trans (blocks.mem_columns.mp kept.2))
  have inBounds {q : Gap word} (qm : q ∈ blocks.columns i) (f : Bool) :
      coord (false, g) ≤ coord (f, q) ∧ coord (f, q) ≤ coord (true, g) := by
    rw [columns] at qm
    simp only [Finset.mem_insert, Finset.mem_singleton] at qm
    rcases qm with rfl | rfl | rfl | rfl
    exacts [around ag f, around bg f, around cg f, wall_bounds coord ordered _ f]
  change ¬ BetweenWalls (coord (e, t.castSucc))
    (coord (e ^^ (word.get t).switchWalls, t.succ)) (coord (d, p))
  rcases external_port_shape blocks adjacent columns uCross port mem with rfl | ⟨rfl, uAt⟩ | ⟨rfl, uAt⟩
  · apply link_avoids_walls
    have left := inBounds kept.1 e
    have right := inBounds kept.2 (e ^^ (word.get t).switchWalls)
    cases d
    · exact Or.inl ⟨left.1, right.1⟩
    · exact Or.inr ⟨left.2, right.2⟩
  · obtain rfl := opposite_ray_at_left_port blocks adjacent columns uAt kept ne side
    rw [atB]
    apply link_avoids_walls
    have pos : u.val + 1 = r.val := congrArg Fin.val uAt
    rcases aExtreme (by omega) with ⟨ab, ac⟩ | ⟨ba, ca⟩
    · exact Or.inl ⟨(wallLt ab _ _).le, (wallLt ac _ _).le⟩
    · exact Or.inr ⟨(wallLt ba _ _).le, (wallLt ca _ _).le⟩
  · obtain rfl := opposite_ray_at_right_port blocks adjacent columns uAt kept ne side
    apply link_avoids_walls
    have pos : u.val = s.val + 1 := congrArg Fin.val uAt
    rcases cExtreme (by have := u.isLt; omega) with ⟨ca, cb⟩ | ⟨ac, bc⟩
    · exact Or.inl ⟨(wallLt ca _ _).le, (wallLt cb _ _).le⟩
    · exact Or.inr ⟨(wallLt ac _ _).le, (wallLt bc _ _).le⟩

/-- Two opposite rays force the three consecutive lower tunnels into a
monotone wall order, so the ceiling and the lower run can be certified
using the laminar coordinates of the checked diagram. -/
theorem Blocks.exists_local_wall_order_of_consecutive_opposite_rays
    {g : Gap word} {r s : Fin word.length}
    (adjacent : r.succ = s.castSucc)
    (seesR : VisibleToGap x height r g) (seesS : VisibleToGap x height s g)
    (opposite : word.get r ≠ word.get s)
    (columns : blocks.columns i = {r.castSucc, r.succ, s.succ, g})
    (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (stations : ∀ {p q}, IsStation word p → x p = x q → p = q)
    (checked : check (drawWord x height) = true) :
    Nonempty (blocks.LocalWallOrder height i) := by
  obtain ⟨coord, inj, ordered, laminar, contains, step, _⟩ :=
    RayStationStack.exists_laminar_coordinates first order injective stations checked
  let a := r.castSucc
  let b := r.succ
  let c := s.succ
  let interval := coordinateInterval coord
  have enclosed (t : Fin word.length) (sees : VisibleToGap x height t g) :
      InsideTunnel (interval t.castSucc) (interval g) ∧ InsideTunnel (interval t.succ) (interval g) := by
    refine ⟨contains (gap_overlap_at_end sees.2.1 (order.gaps t.castSucc) (Or.inr rfl)).symm sees.2.2.1,
      contains (gap_overlap_at_end sees.2.1 (order.gaps t.succ) (Or.inl rfl)).symm ?_⟩
    rw [← ray_same_run t sees.1]
    exact sees.2.2.1
  obtain ⟨ag, bg⟩ := enclosed r seesR
  obtain ⟨_, cg⟩ := enclosed s seesS
  have monotone : (BelowTunnel (interval a) (interval b) ∧ BelowTunnel (interval b) (interval c)) ∨
      (BelowTunnel (interval c) (interval b) ∧ BelowTunnel (interval b) (interval a)) :=
    monotone_tunnels_of_consecutive_opposite_rays adjacent seesR.1 seesS.1 opposite interval (step r) (step s)
  have transBelow {p q t : Gap word}
      (pq : BelowTunnel (interval p) (interval q)) (qt : BelowTunnel (interval q) (interval t)) :
      BelowTunnel (interval p) (interval t) := pq.trans ((ordered q).trans qt)
  refine blocks.exists_local_wall_order_of_four_gap_coordinates adjacent columns coord inj.injOn
    ordered (fun _ _ ne => laminar ne) (fun t _ => step t) (fun _ _ => contains) ag bg cg ?_ ?_
  · intro _
    exact monotone.imp (fun ⟨ab, bc⟩ => ⟨ab, transBelow ab bc⟩)
      (fun ⟨cb, ba⟩ => ⟨ba, transBelow cb ba⟩)
  · intro _
    exact monotone.elim (fun ⟨ab, bc⟩ => Or.inr ⟨transBelow ab bc, bc⟩)
      (fun ⟨cb, ba⟩ => Or.inl ⟨transBelow cb ba, cb⟩)

/-- The covered ceiling and its three lower tunnels admit a local
wall order for assembly. -/
theorem CoveredFourGapChain.exists_local_wall_order
    {g : Gap word} {j k : Fin word.length}
    (chain : CoveredFourGapChain (height := height) blocks (i := i) g j k)
    (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (stations : ∀ {p q}, IsStation word p → x p = x q → p = q)
    (checked : check (drawWord x height) = true) :
    Nonempty (blocks.LocalWallOrder height i) := by
  obtain ⟨r, s, adjacent, seesR, seesS, opposite, columns⟩ := chain.consecutive_visible_word_rays blocks
  exact blocks.exists_local_wall_order_of_consecutive_opposite_rays adjacent seesR seesS opposite columns
    order injective stations checked

end MapFolding.ComponentAssembly
