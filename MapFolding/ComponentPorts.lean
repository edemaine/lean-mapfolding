import MapFolding.ComponentAssembly

/-! Noncrossing across two neighboring interfaces can be checked within
their shared component. Only the layer direction of the right interface
is needed. -/

namespace MapFolding.ComponentAssembly.Blocks

open GluingCandidate StackAssembly

variable {word : List Junction} {x : WordPoint word → Nat} {first : Bool}
variable (blocks : Blocks first x)

private theorem neighbors_no_alternation {l p q r : Nat}
    (outer : (l < p ∧ l < q ∧ l < r) ∨ (p < l ∧ q < l ∧ r < l))
    (right : (p < r ∧ q < r) ∨ (r < p ∧ r < q)) (distinct : p ≠ q) :
    ¬ Alternates l p q r ↔ (p < q ↔ p < r) := by
  unfold Alternates
  rcases outer with ⟨lp, lq, lr⟩ | ⟨pl, ql, rl⟩ <;>
    rcases right with ⟨pr, qr⟩ | ⟨rp, rq⟩
  · simp only [min_eq_left lp.le, max_eq_right lp.le, min_eq_left qr.le, max_eq_right qr.le]
    omega
  · simp only [min_eq_left lp.le, max_eq_right lp.le, min_eq_right rq.le, max_eq_left rq.le]
    omega
  · simp only [min_eq_right pl.le, max_eq_left pl.le, min_eq_left qr.le, max_eq_right qr.le]
    omega
  · simp only [min_eq_right pl.le, max_eq_left pl.le, min_eq_right rq.le, max_eq_left rq.le]
    omega

private theorem ray_links_at_facing_walls (coord : Wall word.length → Nat) {j k : Fin word.length}
    (rayJ : (word.get j).switchWalls = true) (rayK : (word.get k).switchWalls = true) :
    (∀ a b, ¬ linkCrosses coord (link word.get j a) (link word.get k b)) ↔
    ∀ a b : Bool, ¬ Alternates
      (coord (!a, leftTunnelColumn word j)) (coord (a, rightTunnelColumn word j))
      (coord (b, leftTunnelColumn word k)) (coord (!b, rightTunnelColumn word k)) := by
  simp only [linkCrosses, link, rayJ, rayK, Bool.xor_true]
  cases travelJ : goingRight word j.val <;> cases travelK : goingRight word k.val <;>
    simp only [Bool.forall_bool, leftTunnelColumn, rightTunnelColumn, travelJ, travelK,
      Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.not_true, Alternates, min_comm, max_comm] <;> tauto

/-- Two rays joining consecutive interfaces have noncrossing links
exactly when their tunnels in the shared component are separated in
the direction prescribed by the right interface. -/
theorem links_noncrossing_of_adjacent_interfaces_iff
    (rank : WallRanks word.length) {j k : Fin word.length}
    (jCross : blocks.index j.castSucc ≠ blocks.index j.succ)
    (kCross : blocks.index k.castSucc ≠ blocks.index k.succ)
    (shared : blocks.index (rightTunnelColumn word j) = blocks.index (leftTunnelColumn word k))
    (distinct : ∀ a b : Bool, rank (a, rightTunnelColumn word j) ≠ rank (b, leftTunnelColumn word k))
    (ordered : ∀ g, rank (false, g) < rank (true, g)) :
    (∀ a b, ¬ linkCrosses (blocks.coordinate rank) (link word.get j a) (link word.get k b)) ↔
      if RayStationStack.leftBelow first word k then
        BelowTunnel (wallInterval rank (rightTunnelColumn word j)) (wallInterval rank (leftTunnelColumn word k))
      else
        BelowTunnel (wallInterval rank (leftTunnelColumn word k)) (wallInterval rank (rightTunnelColumn word j)) := by
  obtain ⟨rayJ, _, i, jl, jr, _⟩ := blocks.atBoundary j jCross
  obtain ⟨rayK, _, t, kl, kr, dir⟩ := blocks.atBoundary k kCross
  let left := leftTunnelColumn word j
  let p := rightTunnelColumn word j
  let q := leftTunnelColumn word k
  let right := rightTunnelColumn word k
  let coord := blocks.coordinate rank
  have atP : blocks.index p = t.castSucc := shared.trans kl
  have lp : blocks.index left < blocks.index p := by
    rw [show blocks.index left = i.castSucc from jl, show blocks.index p = i.succ from jr]
    exact Nat.lt_succ_self _
  have lq : blocks.index left < blocks.index q := lp.trans_eq shared
  have qr : blocks.index q < blocks.index right := by
    rw [show blocks.index q = t.castSucc from kl, show blocks.index right = t.succ from kr]
    exact Nat.lt_succ_self _
  have lr := lq.trans qr
  have pr := shared.trans_lt qr
  have leftCmp {a b : Bool} {g : Gap word} (later : blocks.index left < blocks.index g) :
      coord (a, left) < coord (b, g) ↔ blocks.direction i = true := by
    have lt := blocks.coordinate_lt_across rank (p := (a, left)) (q := (b, g)) later.ne
    rw [lt]
    have bound : (blocks.index left).val < blocks.boundaries := by
      rw [show blocks.index left = i.castSucc from jl]
      exact i.isLt
    have eq : (⟨(blocks.index left).val, bound⟩ : Fin blocks.boundaries) = i :=
      Fin.ext (congrArg (fun c : Fin (blocks.boundaries + 1) => c.val) jl)
    rw [stripRank_lt_of_lt blocks.direction later bound, eq]
  have rightCmp {a b : Bool} {g : Gap word} (side : blocks.index g = t.castSucc)
      (later : blocks.index g < blocks.index right) :
      coord (a, g) < coord (b, right) ↔ RayStationStack.leftBelow first word k = true := by
    rw [blocks.coordinate_lt_across rank (p := (a, g)) (q := (b, right)) later.ne]
    have bound : (blocks.index g).val < blocks.boundaries := by rw [side]; exact t.isLt
    have eq : (⟨(blocks.index g).val, bound⟩ : Fin blocks.boundaries) = t := Fin.ext (congrArg (fun c : Fin (blocks.boundaries + 1) => c.val) side)
    rw [stripRank_lt_of_lt blocks.direction later bound, eq, dir]
  have different {u v : Wall word.length} (sep : blocks.index u.2 ≠ blocks.index v.2) :
      coord u ≠ coord v := by
    intro eq
    have l := blocks.coordinate_lt_across rank (p := u) (q := v) sep
    have r := blocks.coordinate_lt_across rank (p := v) (q := u) sep.symm
    rcases lt_or_gt_of_ne (fun same => sep (stripRank_injective blocks.direction same)) with lt | lt
    · exact (l.mpr lt).ne eq
    · exact (r.mpr lt).ne eq.symm
  rw [ray_links_at_facing_walls coord rayJ rayK]
  have compare (a b : Bool) :
      ¬ Alternates (coord (!a, left)) (coord (a, p)) (coord (b, q)) (coord (!b, right)) ↔
        (rank (a, p) < rank (b, q) ↔ RayStationStack.leftBelow first word k = true) := by
    have outer : (coord (!a, left) < coord (a, p) ∧ coord (!a, left) < coord (b, q) ∧
        coord (!a, left) < coord (!b, right)) ∨
        (coord (a, p) < coord (!a, left) ∧ coord (b, q) < coord (!a, left) ∧
        coord (!b, right) < coord (!a, left)) := by
      by_cases low : blocks.direction i = true
      · exact Or.inl ⟨(leftCmp lp).mpr low, (leftCmp lq).mpr low, (leftCmp lr).mpr low⟩
      · exact Or.inr ⟨lt_of_le_of_ne (Nat.le_of_not_gt (mt (leftCmp lp).mp low)) (different lp.ne'),
          lt_of_le_of_ne (Nat.le_of_not_gt (mt (leftCmp lq).mp low)) (different lq.ne'),
          lt_of_le_of_ne (Nat.le_of_not_gt (mt (leftCmp lr).mp low)) (different lr.ne')⟩
    have rightOrder : (coord (a, p) < coord (!b, right) ∧ coord (b, q) < coord (!b, right)) ∨
        (coord (!b, right) < coord (a, p) ∧ coord (!b, right) < coord (b, q)) := by
      by_cases low : RayStationStack.leftBelow first word k = true
      · exact Or.inl ⟨(rightCmp atP pr).mpr low, (rightCmp kl qr).mpr low⟩
      · exact Or.inr ⟨lt_of_le_of_ne (Nat.le_of_not_gt (mt (rightCmp atP pr).mp low)) (different pr.ne'),
          lt_of_le_of_ne (Nat.le_of_not_gt (mt (rightCmp kl qr).mp low)) (different qr.ne')⟩
    have within := blocks.coordinate_lt_within rank (p := (a, p)) (q := (b, q)) shared
    have ne : coord (a, p) ≠ coord (b, q) := by
      rcases lt_or_gt_of_ne (distinct a b) with lt | gt
      · exact (within.mpr lt).ne
      · exact ((blocks.coordinate_lt_within rank shared.symm).mpr gt).ne'
    rw [neighbors_no_alternation outer rightOrder ne, within, rightCmp atP pr]
  change (∀ a b : Bool, ¬ Alternates (coord (!a, left)) (coord (a, p)) (coord (b, q)) (coord (!b, right))) ↔
    if RayStationStack.leftBelow first word k then BelowTunnel (wallInterval rank p) (wallInterval rank q)
    else BelowTunnel (wallInterval rank q) (wallInterval rank p)
  simp only [compare]
  have pOrdered := ordered p
  have qOrdered := ordered q
  cases direction : RayStationStack.leftBelow first word k
  · simp only [Bool.false_eq_true, iff_false, ↓reduceIte, BelowTunnel, wallInterval, ← Fin.lt_def]
    refine ⟨fun h => lt_of_le_of_ne (le_of_not_gt (h false true)) (distinct false true).symm, ?_⟩
    intro below a b
    cases a <;> cases b <;> omega
  · simp only [iff_true, ↓reduceIte, BelowTunnel, wallInterval, ← Fin.lt_def]
    refine ⟨fun h => h true false, ?_⟩
    intro below a b
    cases a <;> cases b <;> omega

/-- A joining link and a link inside its destination component avoid
one another exactly when the joining port is exposed to that internal
link in the destination order. -/
theorem joining_internal_noncrossing_iff (rank : WallRanks word.length)
    {port remote u v : Wall word.length}
    (remoteApart : blocks.index port.2 ≠ blocks.index remote.2)
    (withinU : blocks.index port.2 = blocks.index u.2)
    (withinV : blocks.index port.2 = blocks.index v.2) :
    ¬ linkCrosses (blocks.coordinate rank) (port, remote) (u, v) ↔
      ¬ TunnelWallOrder.BetweenWalls (rank u).val (rank v).val (rank port).val := by
  let coord := blocks.coordinate rank
  have uCmp := blocks.coordinate_lt_across rank (p := remote) (q := u) (by simpa only [← withinU] using remoteApart.symm)
  have vCmp := blocks.coordinate_lt_across rank (p := remote) (q := v) (by simpa only [← withinV] using remoteApart.symm)
  have pCmp := blocks.coordinate_lt_across rank (p := remote) (q := port) remoteApart.symm
  have uRev := blocks.coordinate_lt_across rank (p := u) (q := remote) (by simpa only [← withinU] using remoteApart)
  have vRev := blocks.coordinate_lt_across rank (p := v) (q := remote) (by simpa only [← withinV] using remoteApart)
  have pRev := blocks.coordinate_lt_across rank (p := port) (q := remote) remoteApart
  have same : TunnelWallOrder.BetweenWalls (coord u) (coord v) (coord port) ↔
      TunnelWallOrder.BetweenWalls (rank u).val (rank v).val (rank port).val := by
    dsimp only [coord]
    simp only [TunnelWallOrder.BetweenWalls, blocks.coordinate_lt_within rank withinU,
      blocks.coordinate_lt_within rank withinU.symm, blocks.coordinate_lt_within rank withinV,
      blocks.coordinate_lt_within rank withinV.symm, Fin.lt_def]
  rw [← same]
  change ¬ Alternates (coord port) (coord remote) (coord u) (coord v) ↔
    ¬ TunnelWallOrder.BetweenWalls (coord u) (coord v) (coord port)
  have separate := lt_or_gt_of_ne (fun eq => remoteApart (stripRank_injective blocks.direction eq))
  rcases separate with low | high
  · have hu : coord u < coord remote := uRev.mpr (withinU ▸ low)
    have hv : coord v < coord remote := vRev.mpr (withinV ▸ low)
    have hp : coord port < coord remote := pRev.mpr low
    by_cases uv : coord u ≤ coord v
    · simp only [Alternates, min_eq_left uv, max_eq_right uv, min_eq_left hp.le, max_eq_right hp.le,
        TunnelWallOrder.BetweenWalls]
      omega
    · simp only [Alternates, min_eq_right (Nat.le_of_not_ge uv), max_eq_left (Nat.le_of_not_ge uv),
        min_eq_left hp.le, max_eq_right hp.le, TunnelWallOrder.BetweenWalls]
      omega
  · have hu : coord remote < coord u := uCmp.mpr (withinU ▸ high)
    have hv : coord remote < coord v := vCmp.mpr (withinV ▸ high)
    have hp : coord remote < coord port := pCmp.mpr high
    by_cases uv : coord u ≤ coord v
    · simp only [Alternates, min_eq_left uv, max_eq_right uv, min_eq_right hp.le, max_eq_left hp.le,
        TunnelWallOrder.BetweenWalls]
      omega
    · simp only [Alternates, min_eq_right (Nat.le_of_not_ge uv), max_eq_left (Nat.le_of_not_ge uv),
        min_eq_right hp.le, max_eq_left hp.le, TunnelWallOrder.BetweenWalls]
      omega

/-- Local conditions at component interfaces. Internal links are
checked within their component, a joining link must expose each port
to internal links on its side, and neighboring interfaces must order
their facing tunnels within their shared component. -/
structure PortConditions (rank : WallRanks word.length) : Prop where
  internal : ∀ j k : Fin word.length, j ≠ k → j.val % 2 = k.val % 2 →
    blocks.index j.castSucc = blocks.index j.succ →
    blocks.index k.castSucc = blocks.index k.succ →
    blocks.index j.castSucc = blocks.index k.castSucc →
    ∀ a b, ¬ linkCrosses (fun p => (rank p).val) (link word.get j a) (link word.get k b)
  exposed : ∀ j k : Fin word.length, j.val % 2 = k.val % 2 →
    blocks.index j.castSucc ≠ blocks.index j.succ →
    blocks.index k.castSucc = blocks.index k.succ →
    ∀ a b, let e := link word.get j a; let f := link word.get k b
      ∀ p ∈ [e.1, e.2], blocks.index p.2 = blocks.index k.castSucc →
        ¬ TunnelWallOrder.BetweenWalls (rank f.1).val (rank f.2).val (rank p).val
  adjacent : ∀ j k : Fin word.length, j.val % 2 = k.val % 2 →
    blocks.index j.castSucc ≠ blocks.index j.succ →
    blocks.index k.castSucc ≠ blocks.index k.succ →
    blocks.index (rightTunnelColumn word j) = blocks.index (leftTunnelColumn word k) →
    if RayStationStack.leftBelow first word k then
      BelowTunnel (wallInterval rank (rightTunnelColumn word j)) (wallInterval rank (leftTunnelColumn word k))
    else
      BelowTunnel (wallInterval rank (leftTunnelColumn word k)) (wallInterval rank (rightTunnelColumn word j))

private theorem ray_ports_of_incident {j : Fin word.length} {g : Gap word} (mem : g ∈ [j.castSucc, j.succ]) :
    g = leftTunnelColumn word j ∨ g = rightTunnelColumn word j := by
  cases travel : goingRight word j.val <;>
    simpa [leftTunnelColumn, rightTunnelColumn, travel, or_comm] using mem

private theorem adjacent_interfaces_of_share {j k : Fin word.length}
    (jCross : blocks.index j.castSucc ≠ blocks.index j.succ)
    (kCross : blocks.index k.castSucc ≠ blocks.index k.succ)
    (share : ∃ g ∈ [j.castSucc, j.succ], ∃ h ∈ [k.castSucc, k.succ], blocks.index g = blocks.index h)
    (different : ¬ (blocks.index (leftTunnelColumn word j) = blocks.index (leftTunnelColumn word k) ∧
      blocks.index (rightTunnelColumn word j) = blocks.index (rightTunnelColumn word k))) :
    blocks.index (rightTunnelColumn word j) = blocks.index (leftTunnelColumn word k) ∨
      blocks.index (rightTunnelColumn word k) = blocks.index (leftTunnelColumn word j) := by
  obtain ⟨_, _, i, jl, jr, _⟩ := blocks.atBoundary j jCross
  obtain ⟨_, _, t, kl, kr, _⟩ := blocks.atBoundary k kCross
  obtain ⟨g, gj, h, hk, same⟩ := share
  have diff : i.val ≠ t.val := fun eq => by
    have it := Fin.ext eq
    subst t
    exact different ⟨jl.trans kl.symm, jr.trans kr.symm⟩
  have gBlock : (blocks.index g).val = i.val ∨ (blocks.index g).val = i.val + 1 := by
    rcases ray_ports_of_incident gj with rfl | rfl
    · exact Or.inl (congrArg Fin.val jl)
    · exact Or.inr (congrArg Fin.val jr)
  have hBlock : (blocks.index h).val = t.val ∨ (blocks.index h).val = t.val + 1 := by
    rcases ray_ports_of_incident hk with rfl | rfl
    · exact Or.inl (congrArg Fin.val kl)
    · exact Or.inr (congrArg Fin.val kr)
  have coincident := congrArg Fin.val same
  rw [jl, jr, kl, kr]
  simp only [Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]
  omega

private theorem shared_internal_of_share {j k : Fin word.length}
    (jInternal : blocks.index j.castSucc = blocks.index j.succ)
    (kInternal : blocks.index k.castSucc = blocks.index k.succ)
    (share : ∃ g ∈ [j.castSucc, j.succ], ∃ h ∈ [k.castSucc, k.succ], blocks.index g = blocks.index h) :
    blocks.index j.castSucc = blocks.index k.castSucc := by
  obtain ⟨g, gj, h, hk, same⟩ := share
  simp only [List.mem_cons, List.not_mem_nil, or_false] at gj hk
  rcases gj with rfl | rfl <;> rcases hk with rfl | rfl <;>
    simpa only [← jInternal, ← kInternal] using same

private theorem joining_internal_of_port_conditions (rank : WallRanks word.length)
    (ports : blocks.PortConditions rank) {j k : Fin word.length}
    (jCross : blocks.index j.castSucc ≠ blocks.index j.succ)
    (kInternal : blocks.index k.castSucc = blocks.index k.succ)
    (side : j.val % 2 = k.val % 2)
    (share : ∃ g ∈ [j.castSucc, j.succ], ∃ h ∈ [k.castSucc, k.succ], blocks.index g = blocks.index h)
    (a b : Bool) :
    ¬ linkCrosses (blocks.coordinate rank) (link word.get j a) (link word.get k b) := by
  let e := link word.get j a
  let f := link word.get k b
  obtain ⟨g, gj, h, hk, same⟩ := share
  have atK : blocks.index h = blocks.index k.castSucc := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl
    · rfl
    · exact kInternal.symm
  have common := same.trans atK
  simp only [List.mem_cons, List.not_mem_nil, or_false] at gj
  rcases gj with rfl | rfl
  · exact (blocks.joining_internal_noncrossing_iff rank (port := e.1) (remote := e.2) (u := f.1) (v := f.2)
      jCross common (common.trans kInternal)).mpr (ports.exposed j k side jCross kInternal a b e.1 (by simp [e]) common)
  · have clear := (blocks.joining_internal_noncrossing_iff rank
      (port := e.2) (remote := e.1) (u := f.1) (v := f.2) jCross.symm common
      (common.trans kInternal)).mpr (ports.exposed j k side jCross kInternal a b e.2 (by simp [e]) common)
    exact fun cross => clear (by simpa only [linkCrosses, Alternates, min_comm, max_comm] using cross)

private theorem internal_noncrossing_iff (rank : WallRanks word.length)
    {j k : Fin word.length}
    (jInternal : blocks.index j.castSucc = blocks.index j.succ)
    (kInternal : blocks.index k.castSucc = blocks.index k.succ)
    (same : blocks.index j.castSucc = blocks.index k.castSucc) (a b : Bool) :
    ¬ linkCrosses (blocks.coordinate rank) (link word.get j a) (link word.get k b) ↔
      ¬ linkCrosses (fun p => (rank p).val) (link word.get j a) (link word.get k b) := by
  let e := link word.get j a
  let f := link word.get k b
  let offset := (stripRank blocks.direction (blocks.index j.castSucc)).val * (2 * (word.length + 1))
  have coordAt (p : Wall word.length) (here : blocks.index j.castSucc = blocks.index p.2) :
      blocks.coordinate rank p = offset + (rank p).val := by simp [coordinate, offset, ← here]
  have compare (u v : Wall word.length) :
      offset + (rank u).val < offset + (rank v).val ↔ (rank u).val < (rank v).val := Nat.add_lt_add_iff_left
  change ¬ Alternates (blocks.coordinate rank e.1) (blocks.coordinate rank e.2)
    (blocks.coordinate rank f.1) (blocks.coordinate rank f.2) ↔ _
  rw [coordAt e.1 rfl, coordAt e.2 jInternal, coordAt f.1 same, coordAt f.2 (same.trans kInternal)]
  exact not_congr (alternates_of_comparisons compare e.1 e.2 f.1 f.2)

private theorem distinct_facing_ports {j k : Fin word.length} (different : j ≠ k)
    (side : j.val % 2 = k.val % 2) :
    rightTunnelColumn word j ≠ leftTunnelColumn word k := by
  obtain ⟨_, _, _, _⟩ := TunnelWallOrder.separated_cuts different side
  cases travelJ : goingRight word j.val <;> cases travelK : goingRight word k.val <;>
    simp only [rightTunnelColumn, leftTunnelColumn, travelJ, travelK, Bool.false_eq_true, ↓reduceIte] <;>
    assumption

/-- The internal orders, exposure checks, and comparisons of facing
tunnels suffice to assemble the components into a static stack. -/
theorem exists_layout_of_port_conditions_with_coordinate_comparisons {height : RunIndex word → Nat}
    (rank : WallRanks word.length) (injectiveHeight : Function.Injective height)
    (distinct : ∀ {p q : Wall word.length}, blocks.index p.2 = blocks.index q.2 → rank p = rank q → p = q)
    (ordered : ∀ g, rank (false, g) < rank (true, g))
    (laminar : ∀ {g k}, g ≠ k → blocks.index g = blocks.index k →
      LaminarTunnels (wallInterval rank g) (wallInterval rank k))
    (contains : ∀ {g k}, height (gapRun word g) < height (gapRun word k) → GapOverlap x g k →
      InsideTunnel (wallInterval rank g) (wallInterval rank k))
    (internalStep : ∀ j, blocks.index j.castSucc = blocks.index j.succ →
      TunnelStep (word.get j) (tunnelPhase first word.get j.castSucc)
        (wallInterval rank j.castSucc) (wallInterval rank j.succ))
    (ports : blocks.PortConditions rank) :
    ∃ layout : TunnelWallOrder first word.get, RespectsTunnelNesting layout x height ∧
      ∀ p q, layout.wallRank p < layout.wallRank q ↔ blocks.coordinate rank p < blocks.coordinate rank q := by
  apply blocks.exists_layout_with_coordinate_comparisons rank injectiveHeight distinct ordered laminar contains internalStep
  intro j k different side share notSame a b
  by_cases jInternal : blocks.index j.castSucc = blocks.index j.succ
  · by_cases kInternal : blocks.index k.castSucc = blocks.index k.succ
    · exact (blocks.internal_noncrossing_iff rank jInternal kInternal
        (blocks.shared_internal_of_share jInternal kInternal share) a b).mpr
        (ports.internal j k different side jInternal kInternal (blocks.shared_internal_of_share jInternal kInternal share) a b)
    · have reversed : ∃ g ∈ [k.castSucc, k.succ], ∃ h ∈ [j.castSucc, j.succ], blocks.index g = blocks.index h := by
        obtain ⟨g, gj, h, hk, same⟩ := share
        exact ⟨h, hk, g, gj, same.symm⟩
      exact fun cross => blocks.joining_internal_of_port_conditions rank ports kInternal jInternal side.symm
        reversed b a (Or.symm cross)
  · by_cases kInternal : blocks.index k.castSucc = blocks.index k.succ
    · exact blocks.joining_internal_of_port_conditions rank ports jInternal kInternal side share a b
    · have separate : ¬ (blocks.index (leftTunnelColumn word j) = blocks.index (leftTunnelColumn word k) ∧
          blocks.index (rightTunnelColumn word j) = blocks.index (rightTunnelColumn word k)) :=
        fun h => notSame ⟨jInternal, kInternal, h.1, h.2⟩
      rcases blocks.adjacent_interfaces_of_share jInternal kInternal share separate with jk | kj
      · have nePair (a b : Bool) : rank (a, rightTunnelColumn word j) ≠ rank (b, leftTunnelColumn word k) :=
          fun eq => distinct_facing_ports different side (congrArg Prod.snd (distinct jk eq))
        exact (blocks.links_noncrossing_of_adjacent_interfaces_iff rank jInternal kInternal jk nePair ordered).mpr
          (ports.adjacent j k side jInternal kInternal jk) a b
      · have nePair (a b : Bool) : rank (a, rightTunnelColumn word k) ≠ rank (b, leftTunnelColumn word j) :=
          fun eq => distinct_facing_ports different.symm side.symm (congrArg Prod.snd (distinct kj eq))
        have noCross := (blocks.links_noncrossing_of_adjacent_interfaces_iff rank kInternal jInternal kj nePair ordered).mpr
          (ports.adjacent k j side.symm kInternal jInternal kj) b a
        exact fun cross => noCross (Or.symm cross)

/-- Port conditions give a layout preserving the given order within blocks. -/
theorem exists_layout_of_port_conditions {height : RunIndex word → Nat}
    (rank : WallRanks word.length) (injectiveHeight : Function.Injective height)
    (distinct : ∀ {p q : Wall word.length}, blocks.index p.2 = blocks.index q.2 → rank p = rank q → p = q)
    (ordered : ∀ g, rank (false, g) < rank (true, g))
    (laminar : ∀ {g k}, g ≠ k → blocks.index g = blocks.index k →
      LaminarTunnels (wallInterval rank g) (wallInterval rank k))
    (contains : ∀ {g k}, height (gapRun word g) < height (gapRun word k) → GapOverlap x g k →
      InsideTunnel (wallInterval rank g) (wallInterval rank k))
    (internalStep : ∀ j, blocks.index j.castSucc = blocks.index j.succ →
      TunnelStep (word.get j) (tunnelPhase first word.get j.castSucc)
        (wallInterval rank j.castSucc) (wallInterval rank j.succ))
    (ports : blocks.PortConditions rank) :
    ∃ layout : TunnelWallOrder first word.get, RespectsTunnelNesting layout x height ∧
      (∀ p q : Wall word.length, blocks.index p.2 = blocks.index q.2 →
        (layout.wallRank p < layout.wallRank q ↔ rank p < rank q)) := by
  obtain ⟨layout, nesting, compare⟩ := blocks.exists_layout_of_port_conditions_with_coordinate_comparisons
    rank injectiveHeight distinct ordered laminar contains internalStep ports
  exact ⟨layout, nesting, fun p q same => (compare p q).trans (blocks.coordinate_lt_within rank same)⟩


/-- Every noncrossing concatenation of the component layers satisfies
the local port conditions. -/
theorem port_conditions_of_noncrossing (rank : WallRanks word.length)
    (distinct : ∀ {p q : Wall word.length}, blocks.index p.2 = blocks.index q.2 → rank p = rank q → p = q)
    (ordered : ∀ g, rank (false, g) < rank (true, g))
    (noCross : ∀ j k : Fin word.length, j ≠ k → j.val % 2 = k.val % 2 → ∀ a b,
      ¬ linkCrosses (blocks.coordinate rank) (link word.get j a) (link word.get k b)) :
    blocks.PortConditions rank := by
  constructor
  · intro j k ne side jInternal kInternal same a b
    exact (blocks.internal_noncrossing_iff rank jInternal kInternal same a b).mp (noCross j k ne side a b)
  · intro j k side jCross kInternal a b e f port mem common
    have different : j ≠ k := fun eq => jCross (eq ▸ kInternal)
    have clear := noCross j k different side a b
    change port ∈ [e.1, e.2] at mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · exact (blocks.joining_internal_noncrossing_iff rank (port := e.1) (remote := e.2) (u := f.1) (v := f.2)
        jCross common (common.trans kInternal)).mp clear
    · apply (blocks.joining_internal_noncrossing_iff rank (port := e.2) (remote := e.1) (u := f.1) (v := f.2)
        jCross.symm common (common.trans kInternal)).mp
      exact fun cross => clear (by simpa only [linkCrosses, Alternates, min_comm, max_comm] using cross)
  · intro j k side jCross kCross shared
    have different : j ≠ k := by
      rintro rfl
      obtain ⟨_, _, i, left, right, _⟩ := blocks.atBoundary j jCross
      rw [right, left] at shared
      exact (Nat.succ_ne_self _ (congrArg Fin.val shared))
    have nePair (a b : Bool) : rank (a, rightTunnelColumn word j) ≠ rank (b, leftTunnelColumn word k) :=
      fun eq => distinct_facing_ports different side (congrArg Prod.snd (distinct shared eq))
    exact (blocks.links_noncrossing_of_adjacent_interfaces_iff rank jCross kCross shared nePair ordered).mp
      (noCross j k different side)


/-- If a gap reaches both interface abscissas, the rays at those two
interfaces are on opposite folded sides. -/
theorem opposite_sides_of_spanning_gap {height : RunIndex word → Nat}
    (order : RayDiagram.WordDrawingOrder x height) (injective : Function.Injective height)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : RayDiagram.check (RayDiagram.drawWord x height) = true)
    {j k : Fin word.length} {g : Gap word}
    (left : x (gapLeft word g) = x (markerPoint j)) (right : x (gapRight word g) = x (markerPoint k)) :
    j.val % 2 ≠ k.val % 2 := by
  have parityL := RayStationStack.coincident_point_parity order injective stations checked left
  have parityR := RayStationStack.coincident_point_parity order injective stations checked right
  intro same
  cases travel : goingRight word g.val <;>
    simp only [gapLeft, gapRight, travel, Bool.false_eq_true, ↓reduceIte, markerPoint,
      Fin.val_castSucc, Fin.val_succ] at parityL parityR <;>
    omega


/-- At distinct separators, it is enough for a gap to reach both
abscissas. Since it cannot straddle either, they are its two ends. -/
theorem opposite_sides_of_gap_meeting_separators {height : RunIndex word → Nat}
    (order : RayDiagram.WordDrawingOrder x height) (injective : Function.Injective height)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : RayDiagram.check (RayDiagram.drawWord x height) = true)
    {j k : Fin word.length} {g : Gap word}
    (sepJ : DiagramSeparator x (x (markerPoint j))) (sepK : DiagramSeparator x (x (markerPoint k)))
    (before : x (markerPoint j) < x (markerPoint k))
    (reachesJ : x (gapLeft word g) ≤ x (markerPoint j))
    (reachesK : x (markerPoint k) ≤ x (gapRight word g)) :
    j.val % 2 ≠ k.val % 2 := by
  have left := (sepJ.separated g).resolve_left (before.trans_le reachesK).not_ge
  have right := (sepK.separated g).resolve_right (reachesJ.trans_lt before).not_ge
  exact opposite_sides_of_spanning_gap order injective stations checked
    (le_antisymm reachesJ left) (le_antisymm right reachesK)

end MapFolding.ComponentAssembly.Blocks
