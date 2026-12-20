import MapFolding.ComponentPorts

/-! Assemble partial wall orders on the geometric overlap components. -/

namespace MapFolding.ComponentAssembly

open GluingCandidate StackAssembly TunnelInsertion

variable {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
variable {first : Bool} (blocks : Blocks first x)

/-- The gap columns belonging to one geometric component. -/
def Blocks.columns (component : Fin (blocks.boundaries + 1)) : Finset (Gap word) :=
  Finset.univ.filter (fun p => component = blocks.index p)

@[simp]
theorem Blocks.mem_columns {component : Fin (blocks.boundaries + 1)} {p : Gap word} :
    p ∈ blocks.columns component ↔ component = blocks.index p := by
  simp [Blocks.columns]

/-- A component order preserves overlap nesting and exposes the walls
at which rays join this component to its neighbors. -/
structure Blocks.LocalWallOrder (height : RunIndex word → Nat) (component : Fin (blocks.boundaries + 1)) where
  order : PartialWallOrder first word.get (blocks.columns component)
  contains : ∀ {a b}, a ∈ blocks.columns component → b ∈ blocks.columns component →
    GapOverlap x a b → height (gapRun word a) < height (gapRun word b) →
    InsideTunnel (coordinateInterval order.coord a) (coordinateInterval order.coord b)
  exposed : ∀ {j : Fin word.length}, blocks.index j.castSucc ≠ blocks.index j.succ →
    ∀ {p : Gap word}, (p = j.castSucc ∨ p = j.succ) → p ∈ blocks.columns component →
      ∀ a, order.Exposed (j.val % 2) (a, p)

/-- Local wall orders assemble into a stack once facing same-side
ports at adjacent interfaces are in the required order. -/
theorem Blocks.exists_layout_of_local_wall_orders_with_block_comparisons (injectiveHeight : Function.Injective height)
    (localOrder : ∀ i, blocks.LocalWallOrder height i)
    (adjacent : ∀ j k : Fin word.length, j.val % 2 = k.val % 2 →
      blocks.index j.castSucc ≠ blocks.index j.succ →
      blocks.index k.castSucc ≠ blocks.index k.succ →
      blocks.index (rightTunnelColumn word j) = blocks.index (leftTunnelColumn word k) →
      let coord := (localOrder (blocks.index (rightTunnelColumn word j))).order.coord
      if RayStationStack.leftBelow first word k then
        BelowTunnel (coordinateInterval coord (rightTunnelColumn word j))
          (coordinateInterval coord (leftTunnelColumn word k))
      else BelowTunnel (coordinateInterval coord (leftTunnelColumn word k))
          (coordinateInterval coord (rightTunnelColumn word j))) :
    ∃ layout : TunnelWallOrder first word.get, RespectsTunnelNesting layout x height ∧
      (∀ (p q : Wall word.length) (i : Fin (blocks.boundaries + 1)), p.2 ∈ blocks.columns i →
        q.2 ∈ blocks.columns i → (layout.wallRank p < layout.wallRank q ↔
          (localOrder i).order.coord p < (localOrder i).order.coord q)) ∧
      ∀ p q : Wall word.length, blocks.index p.2 ≠ blocks.index q.2 →
        (layout.wallRank p < layout.wallRank q ↔
          stripRank blocks.direction (blocks.index p.2) < stripRank blocks.direction (blocks.index q.2)) := by
  let key (p : Wall word.length) :=
    toLex (blocks.index p.2, (localOrder (blocks.index p.2)).order.coord p)
  have keyInjective : Function.Injective key := by
    intro p q eq
    have same : blocks.index p.2 = blocks.index q.2 := congrArg Prod.fst (toLex.injective eq)
    have cmp := congrArg Prod.snd (toLex.injective eq)
    change (localOrder (blocks.index p.2)).order.coord p = (localOrder (blocks.index q.2)).order.coord q at cmp
    rw [← same] at cmp
    exact (localOrder _).order.distinct ((blocks.mem_columns).mpr rfl) ((blocks.mem_columns).mpr same) cmp
  obtain ⟨rank, distinct, compares⟩ :=
    exists_rank_of_coordinates (n := 2 * (word.length + 1)) (by simp [Fintype.card_prod]) keyInjective
  have within {p q : Wall word.length} {i} (hp : p.2 ∈ blocks.columns i) (hq : q.2 ∈ blocks.columns i) :
      rank p < rank q ↔ (localOrder i).order.coord p < (localOrder i).order.coord q := by
    have pAt := blocks.mem_columns.mp hp
    have qAt := blocks.mem_columns.mp hq
    have cmp := compares p q
    dsimp only [key] at cmp
    rw [← pAt, ← qAt, Prod.Lex.toLex_lt_toLex] at cmp
    simpa only [lt_self_iff_false, true_and, false_or] using cmp
  have inside {i} {a b : Gap word} (ha : a ∈ blocks.columns i) (hb : b ∈ blocks.columns i) :
      InsideTunnel (wallInterval rank a) (wallInterval rank b) ↔
        InsideTunnel (coordinateInterval (localOrder i).order.coord a) (coordinateInterval (localOrder i).order.coord b) := by
    simp only [InsideTunnel, wallInterval, coordinateInterval, ← Fin.lt_def, within (p := (true, a)) (q := (true, b)) ha hb,
      within (p := (false, b)) (q := (false, a)) hb ha]
  have below {i} {a b : Gap word} (ha : a ∈ blocks.columns i) (hb : b ∈ blocks.columns i) :
      BelowTunnel (wallInterval rank a) (wallInterval rank b) ↔
        BelowTunnel (coordinateInterval (localOrder i).order.coord a) (coordinateInterval (localOrder i).order.coord b) := by
    simp only [BelowTunnel, wallInterval, coordinateInterval, ← Fin.lt_def, within (p := (true, a)) (q := (false, b)) ha hb]
  have ordered (g : Gap word) : rank (false, g) < rank (true, g) := by
    have here := blocks.mem_columns.mpr (rfl : blocks.index g = blocks.index g)
    exact (within here here).mpr ((localOrder _).order.ordered g here)
  have laminar {g k : Gap word} (ne : g ≠ k) (same : blocks.index g = blocks.index k) :
      LaminarTunnels (wallInterval rank g) (wallInterval rank k) := by
    have gIn := blocks.mem_columns.mpr (rfl : blocks.index g = blocks.index g)
    have kIn := blocks.mem_columns.mpr same
    simpa only [LaminarTunnels, inside gIn kIn, inside kIn gIn, below gIn kIn, below kIn gIn] using
      (localOrder _).order.laminar gIn kIn ne
  have contains {g k : Gap word} (low : height (gapRun word g) < height (gapRun word k))
      (overlap : GapOverlap x g k) : InsideTunnel (wallInterval rank g) (wallInterval rank k) := by
    have gIn := blocks.mem_columns.mpr (rfl : blocks.index g = blocks.index g)
    have kIn := blocks.mem_columns.mpr (blocks.overlaps overlap)
    exact (inside gIn kIn).mpr ((localOrder _).contains gIn kIn overlap low)
  have internalStep (j : Fin word.length) (same : blocks.index j.castSucc = blocks.index j.succ) :
      TunnelStep (word.get j) (tunnelPhase first word.get j.castSucc)
        (wallInterval rank j.castSucc) (wallInterval rank j.succ) := by
    have leftIn := blocks.mem_columns.mpr (rfl : blocks.index j.castSucc = blocks.index j.castSucc)
    have rightIn := blocks.mem_columns.mpr same
    have h := (localOrder _).order.step j ⟨leftIn, rightIn⟩
    cases kind : word.get j <;> cases phase : tunnelPhase first word.get j.castSucc <;>
      simpa only [kind, phase, TunnelStep, Bool.false_eq_true, ↓reduceIte,
        inside leftIn rightIn, inside rightIn leftIn, below leftIn rightIn, below rightIn leftIn] using h
  have ports : blocks.PortConditions rank := by
    constructor
    · intro j k ne side jHere kHere same a b
      let i := blocks.index j.castSucc
      have ja : j.castSucc ∈ blocks.columns i := blocks.mem_columns.mpr rfl
      have jb : j.succ ∈ blocks.columns i := blocks.mem_columns.mpr jHere
      have ka : k.castSucc ∈ blocks.columns i := blocks.mem_columns.mpr same
      have kb : k.succ ∈ blocks.columns i := blocks.mem_columns.mpr (same.trans kHere)
      let e := link word.get j a
      let f := link word.get k b
      let p : {p : Wall word.length // p.2 ∈ blocks.columns i} := ⟨e.1, ja⟩
      let q : {p : Wall word.length // p.2 ∈ blocks.columns i} := ⟨e.2, jb⟩
      let r : {p : Wall word.length // p.2 ∈ blocks.columns i} := ⟨f.1, ka⟩
      let s : {p : Wall word.length // p.2 ∈ blocks.columns i} := ⟨f.2, kb⟩
      have compares' (u v : {p : Wall word.length // p.2 ∈ blocks.columns i}) :
          (rank u.val).val < (rank v.val).val ↔ (localOrder i).order.coord u.val < (localOrder i).order.coord v.val :=
        within u.property v.property
      exact fun cross => (localOrder i).order.links j k ⟨ja, jb⟩ ⟨ka, kb⟩ ne side a b
        ((alternates_of_comparisons compares' p q r s).mp cross)
    · intro j k side jCross kHere a b e f p mem atK
      let i := blocks.index k.castSucc
      have ma : f.1.2 ∈ blocks.columns i := blocks.mem_columns.mpr rfl
      have mb : f.2.2 ∈ blocks.columns i := blocks.mem_columns.mpr kHere
      have mp : p.2 ∈ blocks.columns i := blocks.mem_columns.mpr atK.symm
      have port : p.2 = j.castSucc ∨ p.2 = j.succ := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
        exact mem.imp (congrArg Prod.snd) (congrArg Prod.snd)
      have h := (localOrder i).exposed jCross port mp p.1 k ⟨ma, mb⟩ side.symm b
      simp only [TunnelWallOrder.BetweenWalls, ← Fin.lt_def, within ma mp, within mp ma, within mb mp, within mp mb]
      exact h
    · intro j k side jCross kCross shared
      let i := blocks.index (rightTunnelColumn word j)
      have jIn : rightTunnelColumn word j ∈ blocks.columns i := blocks.mem_columns.mpr rfl
      have kIn : leftTunnelColumn word k ∈ blocks.columns i := blocks.mem_columns.mpr shared
      simpa only [below jIn kIn, below kIn jIn] using adjacent j k side jCross kCross shared
  obtain ⟨layout, respects, preserved⟩ := blocks.exists_layout_of_port_conditions_with_coordinate_comparisons rank injectiveHeight
    (fun _ eq => distinct eq) ordered laminar contains internalStep ports
  refine ⟨layout, respects, (fun p q i hp hq => ?_),
    fun p q different => (preserved p q).trans (blocks.coordinate_lt_across rank different)⟩
  have same := (blocks.mem_columns.mp hp).symm.trans (blocks.mem_columns.mp hq)
  exact (preserved p q).trans ((blocks.coordinate_lt_within rank same).trans (within hp hq))

/-- Assemble the local orders while retaining their within-block comparisons. -/
theorem Blocks.exists_layout_of_local_wall_orders (injectiveHeight : Function.Injective height)
    (localOrder : ∀ i, blocks.LocalWallOrder height i)
    (adjacent : ∀ j k : Fin word.length, j.val % 2 = k.val % 2 →
      blocks.index j.castSucc ≠ blocks.index j.succ →
      blocks.index k.castSucc ≠ blocks.index k.succ →
      blocks.index (rightTunnelColumn word j) = blocks.index (leftTunnelColumn word k) →
      let coord := (localOrder (blocks.index (rightTunnelColumn word j))).order.coord
      if RayStationStack.leftBelow first word k then
        BelowTunnel (coordinateInterval coord (rightTunnelColumn word j))
          (coordinateInterval coord (leftTunnelColumn word k))
      else BelowTunnel (coordinateInterval coord (leftTunnelColumn word k))
          (coordinateInterval coord (rightTunnelColumn word j))) :
    ∃ layout : TunnelWallOrder first word.get, RespectsTunnelNesting layout x height ∧
      ∀ (p q : Wall word.length) (i : Fin (blocks.boundaries + 1)), p.2 ∈ blocks.columns i →
        q.2 ∈ blocks.columns i → (layout.wallRank p < layout.wallRank q ↔
          (localOrder i).order.coord p < (localOrder i).order.coord q) := by
  obtain ⟨layout, nesting, compare, _⟩ :=
    blocks.exists_layout_of_local_wall_orders_with_block_comparisons injectiveHeight localOrder adjacent
  exact ⟨layout, nesting, compare⟩

end MapFolding.ComponentAssembly
