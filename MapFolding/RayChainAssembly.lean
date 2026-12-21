import MapFolding.ComponentLocalOrders
import MapFolding.RayChainOrder

/-! Assemble retained components whose ray interfaces form a chain.
The chain orders layer blocks, while each component orders its own walls. -/

namespace MapFolding.ComponentAssembly

open GluingCandidate RayDiagram StackAssembly TunnelInsertion TunnelWallOrder

variable {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
variable {first : Bool} {columns : Finset (Gap word)} {m : Nat}

/-- Consecutive interfaces on the same folded side can be joined
provided the middle ports have the comparison prescribed by the
right interface. The left block can lie on either side of the other
two blocks. -/
theorem ray_links_compatible_of_adjacent_blocks {word : List Junction}
    (coord : Wall word.length → Nat) {j k : Fin word.length}
    (rayJ : (word.get j).switchWalls = true) (rayK : (word.get k).switchWalls = true)
    (outer : ∀ a b c d : Bool,
      let l := coord (a, leftTunnelColumn word j)
      let p := coord (b, rightTunnelColumn word j)
      let q := coord (c, leftTunnelColumn word k)
      let r := coord (d, rightTunnelColumn word k)
      (l < p ∧ l < q ∧ l < r) ∨ (p < l ∧ q < l ∧ r < l))
    (separate : Bool)
    (right : ∀ a b c : Bool,
      let p := coord (a, rightTunnelColumn word j)
      let q := coord (b, leftTunnelColumn word k)
      let r := coord (c, rightTunnelColumn word k)
      if separate then p < r ∧ q < r else r < p ∧ r < q)
    (middle :
      if separate then
        BelowTunnel (coordinateInterval coord (rightTunnelColumn word j))
          (coordinateInterval coord (leftTunnelColumn word k))
      else BelowTunnel (coordinateInterval coord (leftTunnelColumn word k))
        (coordinateInterval coord (rightTunnelColumn word j)))
    (rightOrdered : coord (false, rightTunnelColumn word j) < coord (true, rightTunnelColumn word j))
    (leftOrdered : coord (false, leftTunnelColumn word k) < coord (true, leftTunnelColumn word k)) :
    ∀ a b, ¬ linkCrosses coord (link word.get j a) (link word.get k b) := by
  have noncross (a b c d : Bool) : ¬ Alternates
      (coord (a, leftTunnelColumn word j)) (coord (b, rightTunnelColumn word j))
      (coord (c, leftTunnelColumn word k)) (coord (d, rightTunnelColumn word k)) := by
    let l := coord (a, leftTunnelColumn word j)
    let p := coord (b, rightTunnelColumn word j)
    let q := coord (c, leftTunnelColumn word k)
    let r := coord (d, rightTunnelColumn word k)
    have opp : (l < p ∧ l < q ∧ l < r) ∨ (p < l ∧ q < l ∧ r < l) := outer a b c d
    have rightSide : if separate then p < r ∧ q < r else r < p ∧ r < q := right b c d
    have middleSide : if separate then p < q else q < p := by
      cases s : separate <;> cases b <;> cases c <;>
        simp only [s, Bool.false_eq_true, ↓reduceIte, BelowTunnel, coordinateInterval] at middle ⊢ <;>
        dsimp only [p,q] <;> omega
    change ¬ Alternates l p q r
    rcases opp with ⟨lp,lq,lr⟩ | ⟨pl,ql,rl⟩ <;> cases s : separate <;>
      simp only [s, Bool.false_eq_true, ↓reduceIte] at middleSide rightSide <;>
      unfold Alternates <;> rw [Nat.min_def, Nat.max_def, Nat.min_def, Nat.max_def] <;>
      repeat' first | split | omega
  intro a b
  have proof := noncross (if goingRight word j.val then a else !a)
    (if goingRight word j.val then !a else a)
    (if goingRight word k.val then b else !b)
    (if goingRight word k.val then !b else b)
  cases travelJ : goingRight word j.val <;> cases travelK : goingRight word k.val <;>
    simpa only [linkCrosses, link, rayJ, rayK, Bool.xor_true, leftTunnelColumn, rightTunnelColumn,
      travelJ, travelK, Bool.false_eq_true, ↓reduceIte, Alternates, min_comm, max_comm] using proof

/-- The interfaces inherited from the original word by a chain of retained columns. -/
structure RayChainPartition (first : Bool) (x : WordPoint word → Nat)
    (columns : Finset (Gap word)) (m : Nat) where
  index : Gap word → Fin (m + 1)
  abscissa : Fin m → Nat
  phase : Nat
  advance : Nat → Bool
  overlap : ∀ {p q}, p ∈ columns → q ∈ columns → GapOverlap x p q → index p = index q
  contacts : ∀ j, RetainedCut columns j → index j.castSucc ≠ index j.succ →
    ∃ k : Fin m, (word.get j).switchWalls = true ∧
      index (leftTunnelColumn word j) = k.castSucc ∧ index (rightTunnelColumn word j) = k.succ ∧
      x (markerPoint j) = abscissa k ∧ j.val % 2 = (phase + k.val) % 2 ∧
      RayStationStack.leftBelow first word j = advance k.val

/-- The geometric chain of contacts between retained components. -/
structure RayChainSections (first : Bool) (x : WordPoint word → Nat)
    (columns : Finset (Gap word)) (m : Nat) where
  index : Gap word → Fin (m + 1)
  abscissa : Fin m → Nat
  advance : Nat → Bool
  overlap : ∀ {p q}, p ∈ columns → q ∈ columns → GapOverlap x p q → index p = index q
  contacts : ∀ j, RetainedCut columns j → index j.castSucc ≠ index j.succ →
    ∃ k : Fin m, (word.get j).switchWalls = true ∧
      index (leftTunnelColumn word j) = k.castSucc ∧ index (rightTunnelColumn word j) = k.succ ∧
      x (markerPoint j) = abscissa k ∧
      RayStationStack.leftBelow first word j = advance k.val

def RayChainPartition.sections (chain : RayChainPartition first x columns m) :
    RayChainSections first x columns m :=
  ⟨chain.index, chain.abscissa, chain.advance, chain.overlap, by
    intro j jm cross
    obtain ⟨k, ray, left, right, atX, _, dir⟩ := chain.contacts j jm cross
    exact ⟨k,ray,left,right,atX,dir⟩⟩

namespace RayChainSections

variable (chain : RayChainSections first x columns m)

/-- The retained columns belonging to one lower component. -/
def part (i : Fin (m + 1)) : Finset (Gap word) :=
  columns.filter fun p => chain.index p = i

@[simp] theorem mem_part {p : Gap word} {i : Fin (m + 1)} :
    p ∈ chain.part i ↔ p ∈ columns ∧ chain.index p = i := by
  simp [part]

/-- A child order preserves the geometric nesting of its component and
exposes each port of a junction that leaves that component. -/
structure ChildOrder (height : RunIndex word → Nat) (i : Fin (m + 1)) where
  order : PartialWallOrder first word.get (chain.part i)
  contains : ∀ {p q}, p ∈ chain.part i → q ∈ chain.part i → GapOverlap x p q →
    height (gapRun word p) < height (gapRun word q) →
    InsideTunnel (coordinateInterval order.coord p) (coordinateInterval order.coord q)
  exposed : ∀ j, ¬ RetainedCut (chain.part i) j → ∀ {p}, p ∈ chain.part i →
    (p = j.castSucc ∨ p = j.succ) → ∀ a, order.Exposed (j.val % 2) (a, p)

end RayChainSections

namespace RayChainPartition

variable (chain : RayChainPartition first x columns m)

/-- The retained columns belonging to one lower component. -/
def part (i : Fin (m + 1)) : Finset (Gap word) :=
  columns.filter fun p => chain.index p = i

@[simp] theorem mem_part {p : Gap word} {i : Fin (m + 1)} :
    p ∈ chain.part i ↔ p ∈ columns ∧ chain.index p = i := by
  simp [part]

/-- A child order preserves the geometric nesting of its component and
exposes each port of a junction that leaves that component. -/
structure ChildOrder (height : RunIndex word → Nat) (i : Fin (m + 1)) where
  order : PartialWallOrder first word.get (chain.part i)
  contains : ∀ {p q}, p ∈ chain.part i → q ∈ chain.part i → GapOverlap x p q →
    height (gapRun word p) < height (gapRun word q) →
    InsideTunnel (coordinateInterval order.coord p) (coordinateInterval order.coord q)
  exposed : ∀ j, ¬ RetainedCut (chain.part i) j → ∀ {p}, p ∈ chain.part i →
    (p = j.castSucc ∨ p = j.succ) → ∀ a, order.Exposed (j.val % 2) (a, p)

end RayChainPartition

namespace RayChainSections

variable (chain : RayChainSections first x columns m)

private def localCoord (children : ∀ i, chain.ChildOrder height i) (p : Wall word.length) : Nat :=
  (children (chain.index p.2)).order.coord p

private def width (children : ∀ i, chain.ChildOrder height i) : Nat :=
  Finset.univ.sup fun p => chain.localCoord children p + 1

private theorem localCoord_lt_width (children : ∀ i, chain.ChildOrder height i) (p : Wall word.length) :
    chain.localCoord children p < chain.width children :=
  Nat.lt_of_succ_le (Finset.le_sup (f := fun q => chain.localCoord children q + 1) (Finset.mem_univ p))

private def assembleCoord (children : ∀ i, chain.ChildOrder height i) (rank : Nat → Nat)
    (p : Wall word.length) : Nat :=
  rank (chain.index p.2).val * chain.width children + chain.localCoord children p

private theorem assembleCoord_lt_of_rank_lt (children : ∀ i, chain.ChildOrder height i)
    {rank : Nat → Nat} {p q : Wall word.length}
    (before : rank (chain.index p.2).val < rank (chain.index q.2).val) :
    chain.assembleCoord children rank p < chain.assembleCoord children rank q := by
  have bound : chain.assembleCoord children rank p <
      (rank (chain.index p.2).val + 1) * chain.width children := by
    rw [Nat.add_mul, Nat.one_mul]
    exact Nat.add_lt_add_left (chain.localCoord_lt_width children p) _
  exact bound.trans_le ((Nat.mul_le_mul_right _ before).trans (Nat.le_add_right _ _))

private theorem assembleCoord_lt_iff (children : ∀ i, chain.ChildOrder height i)
    {rank : Nat → Nat} (distinct : ∀ {i j}, i ≤ m → j ≤ m → rank i = rank j → i = j)
    {p q : Wall word.length} (apart : chain.index p.2 ≠ chain.index q.2) :
    chain.assembleCoord children rank p < chain.assembleCoord children rank q ↔
      rank (chain.index p.2).val < rank (chain.index q.2).val := by
  refine ⟨fun before => ?_, chain.assembleCoord_lt_of_rank_lt children⟩
  have diff : rank (chain.index p.2).val ≠ rank (chain.index q.2).val := fun eq =>
    apart (Fin.ext (distinct (Nat.le_of_lt_succ (chain.index p.2).isLt)
      (Nat.le_of_lt_succ (chain.index q.2).isLt) eq))
  rcases lt_or_gt_of_ne diff with lo | hi
  · exact lo
  · exact ((chain.assembleCoord_lt_of_rank_lt children hi).not_gt before).elim

private theorem assembleCoord_same (children : ∀ i, chain.ChildOrder height i) (rank : Nat → Nat)
    (i : Fin (m + 1)) : SameComparisons (chain.part i) (chain.assembleCoord children rank) (children i).order.coord := by
  intro p q pm qm
  rw [mem_part] at pm qm
  unfold assembleCoord localCoord
  rw [pm.2, qm.2, Nat.add_lt_add_iff_left]

private theorem endpoint_pair {j : Fin word.length} (ray : (word.get j).switchWalls = true) (a : Bool) :
    let e := link word.get j a
    let l := (if goingRight word j.val then a else !a, leftTunnelColumn word j)
    let r := (!l.1, rightTunnelColumn word j)
    (e.1 = l ∧ e.2 = r) ∨ (e.1 = r ∧ e.2 = l) := by
  change word[j.val].switchWalls = true at ray
  cases a <;> cases dir : goingRight word j.val <;>
    simp [link, ray, dir, leftTunnelColumn, rightTunnelColumn]

private theorem ray_ports_mem {j : Fin word.length} (kept : RetainedCut columns j) :
    leftTunnelColumn word j ∈ columns ∧ rightTunnelColumn word j ∈ columns := by
  cases dir : goingRight word j.val <;> simp [leftTunnelColumn, rightTunnelColumn, dir, kept.1, kept.2]

private theorem not_alternates_of_external {a b c d : Nat} (apart : a < d ∧ b < d ∧ c < d ∨
    d < a ∧ d < b ∧ d < c) (free : ¬ BetweenWalls a b c) : ¬ Alternates a b c d := by
  unfold BetweenWalls at free
  unfold Alternates
  omega

private theorem not_alternates_of_order_reversed {a b c d : Nat}
    (apart : a < b ∧ c < d ∨ b < a ∧ d < c)
    (reverse : ¬ ((a < c ∧ b < d) ∨ (c < a ∧ d < b))) : ¬ Alternates a b c d := by
  unfold Alternates
  omega

private theorem same_contact_noncrossing (drawing : WordDrawingOrder x height)
    (injective : Function.Injective height) {coord : Wall word.length → Nat}
    {j k : Fin word.length} (ne : j ≠ k) (jRay : (word.get j).switchWalls = true)
    (kRay : (word.get k).switchWalls = true) (aligned : x (markerPoint j) = x (markerPoint k))
    (contains : ∀ {p q}, p ∈ columns → q ∈ columns → GapOverlap x p q →
      height (gapRun word p) < height (gapRun word q) →
      InsideTunnel (coordinateInterval coord p) (coordinateInterval coord q))
    (ordered : ∀ p ∈ columns, coord (false, p) < coord (true, p))
    (jm : RetainedCut columns j) (km : RetainedCut columns k)
    (across : (∀ a b : Bool, coord (a, leftTunnelColumn word j) < coord (b, rightTunnelColumn word j) ∧
        coord (a, leftTunnelColumn word k) < coord (b, rightTunnelColumn word k)) ∨
      (∀ a b : Bool, coord (b, rightTunnelColumn word j) < coord (a, leftTunnelColumn word j) ∧
        coord (b, rightTunnelColumn word k) < coord (a, leftTunnelColumn word k)))
    (a b : Bool) : ¬ linkCrosses coord (link word.get j a) (link word.get k b) := by
  let l := leftTunnelColumn word j
  let r := rightTunnelColumn word j
  let u := leftTunnelColumn word k
  let v := rightTunnelColumn word k
  have nl : GapOverlap x l u := by
    obtain ⟨jl, _⟩ := adjacent_ray_gaps j jRay
    obtain ⟨kl, _⟩ := adjacent_ray_gaps k kRay
    have eq := (congrArg x jl).trans (aligned.trans (congrArg x kl).symm)
    have := drawing.gaps l
    have := drawing.gaps u
    change x (gapRight word l) = x (gapRight word u) at eq
    unfold GapOverlap
    omega
  have nr : GapOverlap x r v := by
    obtain ⟨_, jr⟩ := adjacent_ray_gaps j jRay
    obtain ⟨_, kr⟩ := adjacent_ray_gaps k kRay
    have eq := (congrArg x jr).trans (aligned.trans (congrArg x kr).symm)
    have := drawing.gaps r
    have := drawing.gaps v
    change x (gapLeft word r) = x (gapLeft word v) at eq
    unfold GapOverlap
    omega
  obtain ⟨lm, rm⟩ := ray_ports_mem jm (j := j)
  obtain ⟨um, vm⟩ := ray_ports_mem km (j := k)
  have dl := adjacent_ray_runs j jRay
  have dr := adjacent_ray_runs k kRay
  have ol := ordered l lm
  have oright := ordered r rm
  have ou := ordered u um
  have ov := ordered v vm
  have diff := fun eq => ne (RayParity.ray_eq_of_same_height_and_x drawing.gaps injective jRay kRay eq aligned)
  have reversed (s t : Bool) : ¬ ((coord (s, l) < coord (t, u) ∧ coord (!s, r) < coord (!t, v)) ∨
      (coord (t, u) < coord (s, l) ∧ coord (!t, v) < coord (!s, r))) := by
    rcases lt_or_gt_of_ne diff with low | high
    · have il := contains lm um nl (by rwa [dl.1, dr.1])
      have ir := contains rm vm nr (by rwa [dl.2, dr.2])
      change coord (false, u) < coord (false, l) ∧ coord (true, l) < coord (true, u) at il
      change coord (false, v) < coord (false, r) ∧ coord (true, r) < coord (true, v) at ir
      cases s <;> cases t <;> simp only [Bool.not_false, Bool.not_true] <;> omega
    · have il := contains um lm nl.symm (by rwa [dl.1, dr.1])
      have ir := contains vm rm nr.symm (by rwa [dl.2, dr.2])
      change coord (false, l) < coord (false, u) ∧ coord (true, u) < coord (true, l) at il
      change coord (false, r) < coord (false, v) ∧ coord (true, v) < coord (true, r) at ir
      cases s <;> cases t <;> simp only [Bool.not_false, Bool.not_true] <;> omega
  let s := if goingRight word j.val then a else !a
  let t := if goingRight word k.val then b else !b
  have pair : ¬ Alternates (coord (s, l)) (coord (!s, r)) (coord (t, u)) (coord (!t, v)) := by
    apply not_alternates_of_order_reversed _ (reversed s t)
    exact across.imp (fun h => ⟨(h s (!s)).1, (h t (!t)).2⟩) (fun h => ⟨(h s (!s)).1, (h t (!t)).2⟩)
  have jEnds := endpoint_pair jRay a
  have kEnds := endpoint_pair kRay b
  dsimp only at jEnds kEnds
  unfold linkCrosses
  rcases jEnds with ⟨jL, jR⟩ | ⟨jR, jL⟩ <;>
    rcases kEnds with ⟨kL, kR⟩ | ⟨kR, kL⟩ <;>
    rw [jL, jR, kL, kR] <;> simpa only [Alternates, min_comm, max_comm] using pair

private theorem block_pair_noncrossing {α : Type*} {f rank : α → Nat} {a b c d : α}
    (compare : ∀ {p q}, rank p ≠ rank q → (f p < f q ↔ rank p < rank q))
    (ab : rank a ≠ rank b) (ac : rank a ≠ rank c) (ad : rank a ≠ rank d)
    (bc : rank b ≠ rank c) (bd : rank b ≠ rank d) (cd : rank c ≠ rank d)
    (links : ¬ Alternates (rank a) (rank b) (rank c) (rank d)) :
    ¬ Alternates (f a) (f b) (f c) (f d) := by
  have transfer := alternates_of_comparisons (f := fun i : Fin 4 => (![f a, f b, f c, f d] : Fin 4 → Nat) i)
    (g := ![rank a, rank b, rank c, rank d]) (by
      intro i j
      fin_cases i <;> fin_cases j <;> simp [compare, ab, ac, ad, bc, bd, cd, Ne.symm]) 0 1 2 3
  exact (not_congr transfer).mpr links

/-- Assemble the child orders with prescribed block ranks. Contacts
with disjoint blocks use the rank comparisons. Contacts sharing a
block use a comparison between the two local ports. -/
theorem assemble_with_rank_comparisons (drawing : WordDrawingOrder x height) (injective : Function.Injective height)
    (children : ∀ i, chain.ChildOrder height i) (blockRank : Nat → Nat)
    (distinct : ∀ {i j}, i ≤ m → j ≤ m → blockRank i = blockRank j → i = j)
    (stepRank : ∀ k < m, if chain.advance k then blockRank k < blockRank (k + 1)
      else blockRank (k + 1) < blockRank k)
    (separatedLinks : ∀ (j k : Fin word.length) (u v : Fin m),
      RetainedCut columns j → RetainedCut columns k →
      chain.index j.castSucc ≠ chain.index j.succ → chain.index k.castSucc ≠ chain.index k.succ →
      j.val % 2 = k.val % 2 → u.val + 1 < v.val ∨ v.val + 1 < u.val →
      chain.index (leftTunnelColumn word j) = u.castSucc →
      chain.index (leftTunnelColumn word k) = v.castSucc →
      ¬ Alternates (blockRank u.val) (blockRank (u.val + 1)) (blockRank v.val) (blockRank (v.val + 1)))
    (adjacentLinks : ∀ (j k : Fin word.length) (u v : Fin m),
      RetainedCut columns j → RetainedCut columns k →
      chain.index j.castSucc ≠ chain.index j.succ → chain.index k.castSucc ≠ chain.index k.succ →
      j.val % 2 = k.val % 2 → u.val + 1 = v.val →
      chain.index (rightTunnelColumn word j) = u.succ →
      chain.index (leftTunnelColumn word k) = v.castSucc →
      (if chain.advance v.val then
        BelowTunnel (coordinateInterval (children u.succ).order.coord (rightTunnelColumn word j))
          (coordinateInterval (children u.succ).order.coord (leftTunnelColumn word k))
      else BelowTunnel (coordinateInterval (children u.succ).order.coord (leftTunnelColumn word k))
        (coordinateInterval (children u.succ).order.coord (rightTunnelColumn word j))) ∧
      ((blockRank u.val < blockRank v.val ∧ blockRank u.val < blockRank (v.val + 1)) ∨
        (blockRank v.val < blockRank u.val ∧ blockRank (v.val + 1) < blockRank u.val))) :
    ∃ order : PartialWallOrder first word.get columns,
      (∀ {p q}, p ∈ columns → q ∈ columns → GapOverlap x p q →
        height (gapRun word p) < height (gapRun word q) →
        InsideTunnel (coordinateInterval order.coord p) (coordinateInterval order.coord q)) ∧
      (∀ i, SameComparisons (chain.part i) order.coord (children i).order.coord) ∧
      (∀ {p q : Wall word.length}, chain.index p.2 ≠ chain.index q.2 →
        (order.coord p < order.coord q ↔
          blockRank (chain.index p.2).val < blockRank (chain.index q.2).val)) ∧
      ∀ i {p : Wall word.length}, p.2 ∈ chain.part i → ∀ parity,
        (children i).order.Exposed parity p →
        (∀ j k, RetainedCut columns j → j.val % 2 = parity →
          chain.index j.castSucc ≠ chain.index j.succ →
          chain.index (leftTunnelColumn word j) = (k : Fin m).castSucc →
          chain.index (rightTunnelColumn word j) = k.succ →
          (i ≠ k.castSucc ∧ i ≠ k.succ ∧
            ¬ BetweenWalls (blockRank k.val) (blockRank (k.val + 1)) (blockRank i.val)) ∨
          (i = k.castSucc ∧ ∀ a,
            if chain.advance k.val then (children i).order.coord p ≤
              (children i).order.coord (a, leftTunnelColumn word j)
            else (children i).order.coord (a, leftTunnelColumn word j) ≤ (children i).order.coord p) ∨
          (i = k.succ ∧ ∀ a,
            if chain.advance k.val then (children i).order.coord (a, rightTunnelColumn word j) ≤
              (children i).order.coord p
            else (children i).order.coord p ≤ (children i).order.coord (a, rightTunnelColumn word j))) →
        order.Exposed parity p := by
  let coord := chain.assembleCoord children blockRank
  let group (p : Wall word.length) := chain.index p.2
  let rank (p : Wall word.length) := blockRank (group p).val
  have fromRank {p q : Wall word.length} : rank p < rank q → coord p < coord q :=
    chain.assembleCoord_lt_of_rank_lt children
  have ranksDistinct {p q : Wall word.length} (apart : group p ≠ group q) : rank p ≠ rank q := by
    intro eq
    apply apart
    apply Fin.ext
    exact distinct (Nat.le_of_lt_succ (group p).isLt) (Nat.le_of_lt_succ (group q).isLt) eq
  have across {p q : Wall word.length} (apart : rank p ≠ rank q) : coord p < coord q ↔ rank p < rank q :=
    chain.assembleCoord_lt_iff children distinct (fun eq => apart (congrArg (fun i : Fin (m + 1) => blockRank i.val) eq))
  have compare (i : Fin (m + 1)) : SameComparisons (chain.part i) coord (children i).order.coord :=
    chain.assembleCoord_same children blockRank i
  let child (i : Fin (m + 1)) := (children i).order.reindex coord (compare i)
  have within {p : Gap word} (mem : p ∈ columns) : p ∈ chain.part (chain.index p) :=
    chain.mem_part.mpr ⟨mem, rfl⟩
  have keptIn {j : Fin word.length} (mem : RetainedCut columns j)
      (same : chain.index j.castSucc = chain.index j.succ) :
      RetainedCut (chain.part (chain.index j.castSucc)) j :=
    ⟨within mem.1, chain.mem_part.mpr ⟨mem.2, same.symm⟩⟩
  have below {p q : Gap word} (cmp : blockRank (chain.index p).val < blockRank (chain.index q).val) :
      BelowTunnel (coordinateInterval coord p) (coordinateInterval coord q) :=
    fromRank (p := (true, p)) (q := (false, q)) cmp
  have ordered (p : Gap word) (mem : p ∈ columns) : coord (false, p) < coord (true, p) :=
    (child (chain.index p)).ordered p (within mem)
  have contains {p q : Gap word} (pm : p ∈ columns) (qm : q ∈ columns) (ov : GapOverlap x p q)
      (low : height (gapRun word p) < height (gapRun word q)) :
      InsideTunnel (coordinateInterval coord p) (coordinateInterval coord q) := by
    have pIn := within pm
    have qIn := chain.mem_part.mpr ⟨qm, (chain.overlap pm qm ov).symm⟩
    have nest := (children (chain.index p)).contains pIn qIn ov low
    exact ⟨(compare _ (p := (false, q)) (q := (false, p)) qIn pIn).mpr nest.1,
      (compare _ (p := (true, p)) (q := (true, q)) pIn qIn).mpr nest.2⟩
  have mixed {j k : Fin word.length} (jm : RetainedCut columns j) (km : RetainedCut columns k)
      (jCross : chain.index j.castSucc ≠ chain.index j.succ)
      (kSame : chain.index k.castSucc = chain.index k.succ) (side : j.val % 2 = k.val % 2)
      (a b : Bool) : ¬ linkCrosses coord (link word.get j a) (link word.get k b) := by
    let i := chain.index k.castSucc
    have hk := keptIn km kSame
    have endpoint {p q : Wall word.length} (pIn : p.2 ∈ chain.part i)
        (inc : p.2 = j.castSucc ∨ p.2 = j.succ) (out : group q ≠ i) :
        ¬ Alternates (coord (link word.get k b).1) (coord (link word.get k b).2) (coord p) (coord q) := by
      have leaves : ¬ RetainedCut (chain.part i) j := fun mem =>
        jCross ((chain.mem_part.mp mem.1).2.trans (chain.mem_part.mp mem.2).2.symm)
      have free := (SameComparisons.exposed_iff (f := child i) (h := (children i).order)
        (compare i) pIn (j.val % 2)).mpr ((children i).exposed j leaves pIn inc p.1)
      have here : group p = i := (chain.mem_part.mp pIn).2
      have kLeft : group (link word.get k b).1 = i := rfl
      have kRight : group (link word.get k b).2 = i := kSame.symm
      have neq := ranksDistinct (p := p) (q := q) (here ▸ Ne.symm out)
      apply not_alternates_of_external _ (free k hk side.symm b)
      rcases lt_or_gt_of_ne neq with lt | gt
      · exact Or.inl ⟨fromRank (by simpa only [rank, kLeft, here] using lt),
          fromRank (by simpa only [rank, kRight, here] using lt), fromRank lt⟩
      · exact Or.inr ⟨fromRank (by simpa only [rank, kLeft, here] using gt),
          fromRank (by simpa only [rank, kRight, here] using gt), fromRank gt⟩
    by_cases jl : chain.index j.castSucc = i
    · have pIn : (link word.get j a).1.2 ∈ chain.part i := chain.mem_part.mpr ⟨jm.1, jl⟩
      have qOut : group (link word.get j a).2 ≠ i := fun eq => jCross (jl.trans eq.symm)
      have no := endpoint pIn (Or.inl rfl) qOut
      exact fun cross => no (Or.symm cross)
    · by_cases jr : chain.index j.succ = i
      · have pIn : (link word.get j a).2.2 ∈ chain.part i := chain.mem_part.mpr ⟨jm.2, jr⟩
        have no := endpoint (q := (link word.get j a).1) pIn (Or.inr rfl) jl
        exact fun cross => no (by simpa only [linkCrosses, Alternates, min_comm, max_comm] using Or.symm cross)
      · have outside (p : Wall word.length) (out : group p ≠ i) :
            (coord p < coord (link word.get k b).1 ∧ coord p < coord (link word.get k b).2) ∨
              (coord (link word.get k b).1 < coord p ∧ coord (link word.get k b).2 < coord p) := by
          have neq := ranksDistinct (p := p) (q := (link word.get k b).1) out
          rcases lt_or_gt_of_ne neq with lt | gt
          · exact Or.inl ⟨fromRank lt, fromRank (by simpa only [rank, group, link, kSame] using lt)⟩
          · exact Or.inr ⟨fromRank gt, fromRank (by simpa only [rank, group, link, kSame] using gt)⟩
        have l := outside (link word.get j a).1 jl
        have r := outside (link word.get j a).2 jr
        unfold linkCrosses Alternates
        omega
  have joining {j k : Fin word.length} (jm : RetainedCut columns j) (km : RetainedCut columns k)
      (jCross : chain.index j.castSucc ≠ chain.index j.succ)
      (kCross : chain.index k.castSucc ≠ chain.index k.succ) (ne : j ≠ k)
      (side : j.val % 2 = k.val % 2) (a b : Bool) : ¬ linkCrosses coord (link word.get j a) (link word.get k b) := by
    obtain ⟨u, jRay, jl, jr, jX, jDir⟩ := chain.contacts j jm jCross
    obtain ⟨v, kRay, kl, kr, kX, _⟩ := chain.contacts k km kCross
    by_cases same : u = v
    · subst v
      apply same_contact_noncrossing drawing injective ne jRay kRay (jX.trans kX.symm)
        (fun pm qm ov low => contains pm qm ov low) ordered jm km _ a b
      have step := stepRank u.val u.isLt
      cases dir : chain.advance u.val
      · simp only [dir, Bool.false_eq_true, ↓reduceIte] at step
        exact Or.inr fun s t => ⟨fromRank (p := (t, rightTunnelColumn word j)) (q := (s, leftTunnelColumn word j))
          (by simpa only [rank, group, jl, jr, Fin.val_castSucc, Fin.val_succ] using step),
          fromRank (p := (t, rightTunnelColumn word k)) (q := (s, leftTunnelColumn word k))
          (by simpa only [rank, group, kl, kr, Fin.val_castSucc, Fin.val_succ] using step)⟩
      · simp only [dir, ↓reduceIte] at step
        exact Or.inl fun s t => ⟨fromRank (p := (s, leftTunnelColumn word j)) (q := (t, rightTunnelColumn word j))
          (by simpa only [rank, group, jl, jr, Fin.val_castSucc, Fin.val_succ] using step),
          fromRank (p := (s, leftTunnelColumn word k)) (q := (t, rightTunnelColumn word k))
          (by simpa only [rank, group, kl, kr, Fin.val_castSucc, Fin.val_succ] using step)⟩
    have joinAdjacent (j k : Fin word.length) (u v : Fin m)
        (jm : RetainedCut columns j) (km : RetainedCut columns k)
        (jRay : (word.get j).switchWalls = true) (kRay : (word.get k).switchWalls = true)
        (jl : chain.index (leftTunnelColumn word j) = u.castSucc)
        (jr : chain.index (rightTunnelColumn word j) = u.succ)
        (kl : chain.index (leftTunnelColumn word k) = v.castSucc)
        (kr : chain.index (rightTunnelColumn word k) = v.succ)
        (jc : chain.index j.castSucc ≠ chain.index j.succ) (kc : chain.index k.castSucc ≠ chain.index k.succ)
        (side : j.val % 2 = k.val % 2) (next : u.val + 1 = v.val) (a b : Bool) :
        ¬ linkCrosses coord (link word.get j a) (link word.get k b) := by
      have middle : u.succ = v.castSucc := Fin.ext next
      have pMem := chain.mem_part.mpr ⟨(ray_ports_mem jm).2, jr⟩
      have qMem := chain.mem_part.mpr ⟨(ray_ports_mem km).1, kl.trans middle.symm⟩
      obtain ⟨order, outside⟩ := adjacentLinks j k u v jm km jc kc side next jr kl
      have ranks (l r : Gap word) (a b : Bool) :
          blockRank (chain.index l).val < blockRank (chain.index r).val → coord (a,l) < coord (b,r) :=
        fromRank (p := (a,l)) (q := (b,r))
      refine ray_links_compatible_of_adjacent_blocks coord jRay kRay ?_ (chain.advance v.val) ?_ ?_
        (ordered _ (ray_ports_mem jm).2) (ordered _ (ray_ports_mem km).1) a b
      · intro a b c d
        rcases outside with ⟨lo,hi⟩ | ⟨lo,hi⟩
        · exact Or.inl ⟨ranks _ _ a b (by simpa only [jl,jr,Fin.val_castSucc,Fin.val_succ,next] using lo),
            ranks _ _ a c (by simpa only [jl,kl,Fin.val_castSucc] using lo),
            ranks _ _ a d (by simpa only [jl,kr,Fin.val_castSucc,Fin.val_succ] using hi)⟩
        · exact Or.inr ⟨ranks _ _ b a (by simpa only [jl,jr,Fin.val_castSucc,Fin.val_succ,next] using lo),
            ranks _ _ c a (by simpa only [jl,kl,Fin.val_castSucc] using lo),
            ranks _ _ d a (by simpa only [jl,kr,Fin.val_castSucc,Fin.val_succ] using hi)⟩
      · intro a b c
        have step := stepRank v.val v.isLt
        by_cases dir : chain.advance v.val = true
        · simp only [dir, ite_true] at step ⊢
          exact ⟨ranks _ _ a c (by simpa only [jr,kr,Fin.val_succ,next] using step),
            ranks _ _ b c (by simpa only [kl,kr,Fin.val_castSucc,Fin.val_succ] using step)⟩
        · simp only [dir, Bool.false_eq_true, ite_false] at step ⊢
          exact ⟨ranks _ _ c a (by simpa only [jr,kr,Fin.val_succ,next] using step),
            ranks _ _ c b (by simpa only [kl,kr,Fin.val_castSucc,Fin.val_succ] using step)⟩
      · by_cases dir : chain.advance v.val = true
        · simp only [dir, ite_true] at order ⊢
          exact (compare _ pMem qMem).mpr order
        · simp only [dir, Bool.false_eq_true, ite_false] at order ⊢
          exact (compare _ qMem pMem).mpr order
    by_cases uv : u.val + 1 = v.val
    · exact joinAdjacent j k u v jm km jRay kRay jl jr kl kr jCross kCross side uv a b
    by_cases vu : v.val + 1 = u.val
    · exact fun cross => joinAdjacent k j v u km jm kRay jRay kl kr jl jr kCross jCross side.symm vu b a (Or.symm cross)
    have apart : u.val ≠ v.val := fun eq => same (Fin.ext eq)
    have distant : u.val + 1 < v.val ∨ v.val + 1 < u.val := by omega
    have differentGroups : u.castSucc ≠ v.castSucc ∧ u.castSucc ≠ v.succ ∧
        u.succ ≠ v.castSucc ∧ u.succ ≠ v.succ := by
      refine ⟨?_, ?_, ?_, ?_⟩ <;> intro eq <;> have val := congrArg Fin.val eq <;>
        simp only [Fin.val_castSucc, Fin.val_succ] at val <;> omega
    let Jl : Wall word.length := (if goingRight word j.val then a else !a, leftTunnelColumn word j)
    let Jr : Wall word.length := (!Jl.1, rightTunnelColumn word j)
    let Kl : Wall word.length := (if goingRight word k.val then b else !b, leftTunnelColumn word k)
    let Kr : Wall word.length := (!Kl.1, rightTunnelColumn word k)
    have jL : group Jl = u.castSucc := jl
    have jR : group Jr = u.succ := jr
    have kL : group Kl = v.castSucc := kl
    have kR : group Kr = v.succ := kr
    have no : ¬ Alternates (coord Jl) (coord Jr) (coord Kl) (coord Kr) := by
      refine block_pair_noncrossing (fun hp => across hp) ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · exact ranksDistinct (by rw [jL, jR]; exact (show u.castSucc < u.succ from Nat.lt_succ_self _).ne)
      · exact ranksDistinct (by rw [jL, kL]; exact differentGroups.1)
      · exact ranksDistinct (by rw [jL, kR]; exact differentGroups.2.1)
      · exact ranksDistinct (by rw [jR, kL]; exact differentGroups.2.2.1)
      · exact ranksDistinct (by rw [jR, kR]; exact differentGroups.2.2.2)
      · exact ranksDistinct (by rw [kL, kR]; exact (show v.castSucc < v.succ from Nat.lt_succ_self _).ne)
      · simpa only [rank, jL, jR, kL, kR, Fin.val_castSucc, Fin.val_succ] using
          separatedLinks j k u v jm km jCross kCross side distant jl kl
    have jEnds := endpoint_pair jRay a
    have kEnds := endpoint_pair kRay b
    change ((link word.get j a).1 = Jl ∧ (link word.get j a).2 = Jr) ∨ _ at jEnds
    change ((link word.get k b).1 = Kl ∧ (link word.get k b).2 = Kr) ∨ _ at kEnds
    unfold linkCrosses
    rcases jEnds with ⟨jFirst, jSecond⟩ | ⟨jFirst, jSecond⟩ <;>
      rcases kEnds with ⟨kFirst, kSecond⟩ | ⟨kFirst, kSecond⟩ <;>
      rw [jFirst, jSecond, kFirst, kSecond] <;>
      simpa only [Alternates, min_comm, max_comm, Jl, Jr, Kl, Kr] using no
  let assembly : PartialWallOrder first word.get columns := {
    coord := coord
    distinct := by
      intro p pm q qm eq
      by_cases same : group p = group q
      · exact (child (group p)).distinct (within pm) (chain.mem_part.mpr ⟨qm, same.symm⟩) eq
      · rcases lt_or_gt_of_ne (ranksDistinct same) with lo | hi
        · exact ((fromRank lo).ne eq).elim
        · exact ((fromRank hi).ne eq.symm).elim
    ordered := ordered
    laminar := by
      intro p q pm qm diff
      by_cases same : chain.index p = chain.index q
      · exact (child (chain.index p)).laminar (within pm) (chain.mem_part.mpr ⟨qm, same.symm⟩) diff
      · have unequal := ranksDistinct (p := (false, p)) (q := (false, q)) same
        rcases lt_or_gt_of_ne unequal with lo | hi
        · exact Or.inl (below lo)
        · exact Or.inr (Or.inl (below hi))
    step := by
      intro j mem
      by_cases same : chain.index j.castSucc = chain.index j.succ
      · exact (child _).step j (keptIn mem same)
      · obtain ⟨k, ray, left, right, _, dir⟩ := chain.contacts j mem same
        apply RayStationStack.step_of_ray_order first ray
        have step := stepRank k.val k.isLt
        cases cmp : chain.advance k.val <;>
          simp only [cmp, dir, Bool.false_eq_true, ↓reduceIte] at step ⊢ <;>
          apply below <;> simpa only [left, right, Fin.val_castSucc, Fin.val_succ] using step
    links := by
      intro j k jm km ne side a b
      by_cases js : chain.index j.castSucc = chain.index j.succ
      · by_cases ks : chain.index k.castSucc = chain.index k.succ
        · by_cases same : chain.index j.castSucc = chain.index k.castSucc
          · exact (child _).links j k (keptIn jm js) (same ▸ keptIn km ks) ne side a b
          · have unequal := ranksDistinct (p := (link word.get j a).1) (q := (link word.get k b).1) same
            have separated :
                (∀ p q : Bool, coord (if p then (link word.get j a).1 else (link word.get j a).2) <
                  coord (if q then (link word.get k b).1 else (link word.get k b).2)) ∨
                (∀ p q : Bool, coord (if q then (link word.get k b).1 else (link word.get k b).2) <
                  coord (if p then (link word.get j a).1 else (link word.get j a).2)) := by
              rcases lt_or_gt_of_ne unequal with lo | hi
              · exact Or.inl (fun p q => fromRank (by
                  cases p <;> cases q <;> simpa [rank, group, link, ← js, ← ks] using lo))
              · exact Or.inr (fun p q => fromRank (by
                  cases p <;> cases q <;> simpa [rank, group, link, ← js, ← ks] using hi))
            rcases separated with low | high <;> unfold linkCrosses Alternates
            · have := low true true
              have := low true false
              have := low false true
              have := low false false
              simp only [↓reduceIte, Bool.false_eq_true] at *
              omega
            · have := high true true
              have := high true false
              have := high false true
              have := high false false
              simp only [↓reduceIte, Bool.false_eq_true] at *
              omega
        · exact fun cross => mixed km jm ks js side.symm b a (Or.symm cross)
      · by_cases ks : chain.index k.castSucc = chain.index k.succ
        · exact mixed jm km js ks side a b
        · exact joining jm km js ks ne side a b }
  have expose (i : Fin (m + 1)) {p : Wall word.length} (pm : p.2 ∈ chain.part i)
      {parity : Nat} (free : (children i).order.Exposed parity p)
      (safe : ∀ j k, RetainedCut columns j → j.val % 2 = parity →
        chain.index j.castSucc ≠ chain.index j.succ →
        chain.index (leftTunnelColumn word j) = (k : Fin m).castSucc →
        chain.index (rightTunnelColumn word j) = k.succ →
        (i ≠ k.castSucc ∧ i ≠ k.succ ∧
          ¬ BetweenWalls (blockRank k.val) (blockRank (k.val + 1)) (blockRank i.val)) ∨
        (i = k.castSucc ∧ ∀ a,
          if chain.advance k.val then (children i).order.coord p ≤
            (children i).order.coord (a, leftTunnelColumn word j)
          else (children i).order.coord (a, leftTunnelColumn word j) ≤ (children i).order.coord p) ∨
        (i = k.succ ∧ ∀ a,
          if chain.advance k.val then (children i).order.coord (a, rightTunnelColumn word j) ≤
            (children i).order.coord p
          else (children i).order.coord p ≤ (children i).order.coord (a, rightTunnelColumn word j))) :
      assembly.Exposed parity p := by
    have here : group p = i := (chain.mem_part.mp pm).2
    intro j kept side a
    by_cases same : chain.index j.castSucc = chain.index j.succ
    · by_cases eq : chain.index j.castSucc = i
      · have keptHere : RetainedCut (chain.part i) j := eq ▸ keptIn kept same
        exact ((SameComparisons.exposed_iff (f := child i) (h := (children i).order)
          (compare i) pm parity).mpr free) j keptHere side a
      · have neq := ranksDistinct (q := p) (p := (link word.get j a).1) (by rwa [here])
        rcases lt_or_gt_of_ne neq with lt | gt
        · have left := fromRank lt
          have right : coord (link word.get j a).2 < coord p :=
            fromRank (by simpa only [rank, group, link, ← same] using lt)
          change ¬ BetweenWalls (coord (link word.get j a).1) (coord (link word.get j a).2) (coord p)
          unfold BetweenWalls
          omega
        · have left := fromRank gt
          have right : coord p < coord (link word.get j a).2 :=
            fromRank (by simpa only [rank, group, link, ← same] using gt)
          change ¬ BetweenWalls (coord (link word.get j a).1) (coord (link word.get j a).2) (coord p)
          unfold BetweenWalls
          omega
    · obtain ⟨k, ray, left, right, _, _⟩ := chain.contacts j kept same
      let L : Wall word.length := (if goingRight word j.val then a else !a, leftTunnelColumn word j)
      let R : Wall word.length := (!L.1, rightTunnelColumn word j)
      have leftAt : group L = k.castSucc := left
      have rightAt : group R = k.succ := right
      have free : ¬ BetweenWalls (coord L) (coord R) (coord p) := by
        rcases safe j k kept side same left right with separated | atLeft | atRight
        · obtain ⟨notLeft, notRight, between⟩ := separated
          have pl := ranksDistinct (p := p) (q := L) (by rwa [here, leftAt])
          have pr := ranksDistinct (p := p) (q := R) (by rwa [here, rightAt])
          unfold BetweenWalls
          rw [across pl.symm, across pl, across pr.symm, across pr]
          simpa only [BetweenWalls, rank, leftAt, rightAt, here, Fin.val_castSucc, Fin.val_succ] using between
        · have lm : L.2 ∈ chain.part i :=
            chain.mem_part.mpr ⟨(ray_ports_mem kept).1, leftAt.trans atLeft.1.symm⟩
          have bounds := atLeft.2 L.1
          have order := stepRank k.val k.isLt
          cases dir : chain.advance k.val
          · simp only [dir, Bool.false_eq_true, ↓reduceIte] at bounds order
            have rl : coord R < coord L := fromRank (by
              simpa only [rank, rightAt, leftAt, Fin.val_castSucc, Fin.val_succ] using order)
            have lp : coord L ≤ coord p :=
              Nat.le_of_not_gt (fun h => bounds.not_gt ((compare i pm lm).mp h))
            unfold BetweenWalls
            omega
          · simp only [dir, ↓reduceIte] at bounds order
            have lr : coord L < coord R := fromRank (by
              simpa only [rank, leftAt, rightAt, Fin.val_castSucc, Fin.val_succ] using order)
            have pl : coord p ≤ coord L :=
              Nat.le_of_not_gt (fun h => bounds.not_gt ((compare i lm pm).mp h))
            unfold BetweenWalls
            omega
        · have rm : R.2 ∈ chain.part i :=
            chain.mem_part.mpr ⟨(ray_ports_mem kept).2, rightAt.trans atRight.1.symm⟩
          have bounds := atRight.2 R.1
          have order := stepRank k.val k.isLt
          cases dir : chain.advance k.val
          · simp only [dir, Bool.false_eq_true, ↓reduceIte] at bounds order
            have rl : coord R < coord L := fromRank (by
              simpa only [rank, rightAt, leftAt, Fin.val_castSucc, Fin.val_succ] using order)
            have pr : coord p ≤ coord R :=
              Nat.le_of_not_gt (fun h => bounds.not_gt ((compare i rm pm).mp h))
            unfold BetweenWalls
            omega
          · simp only [dir, ↓reduceIte] at bounds order
            have lr : coord L < coord R := fromRank (by
              simpa only [rank, leftAt, rightAt, Fin.val_castSucc, Fin.val_succ] using order)
            have rp : coord R ≤ coord p :=
              Nat.le_of_not_gt (fun h => bounds.not_gt ((compare i pm rm).mp h))
            unfold BetweenWalls
            omega
      have ends := endpoint_pair ray a
      change ((link word.get j a).1 = L ∧ (link word.get j a).2 = R) ∨ _ at ends
      change ¬ BetweenWalls (coord (link word.get j a).1) (coord (link word.get j a).2) (coord p)
      rcases ends with ⟨atL, atR⟩ | ⟨atR, atL⟩ <;>
        rw [atL, atR] <;> simpa only [BetweenWalls, or_comm, L, R] using free
  exact ⟨assembly,contains,compare,fun apart => across (ranksDistinct apart),
    fun i _ pm parity free safe => expose i pm free safe⟩

theorem assemble (drawing : WordDrawingOrder x height) (injective : Function.Injective height)
    (children : ∀ i, chain.ChildOrder height i) (blockRank : Nat → Nat)
    (distinct : ∀ {i j}, i ≤ m → j ≤ m → blockRank i = blockRank j → i = j)
    (stepRank : ∀ k < m, if chain.advance k then blockRank k < blockRank (k + 1)
      else blockRank (k + 1) < blockRank k)
    (separatedLinks : ∀ (j k : Fin word.length) (u v : Fin m),
      RetainedCut columns j → RetainedCut columns k →
      chain.index j.castSucc ≠ chain.index j.succ → chain.index k.castSucc ≠ chain.index k.succ →
      j.val % 2 = k.val % 2 → u.val + 1 < v.val ∨ v.val + 1 < u.val →
      chain.index (leftTunnelColumn word j) = u.castSucc →
      chain.index (leftTunnelColumn word k) = v.castSucc →
      ¬ Alternates (blockRank u.val) (blockRank (u.val + 1)) (blockRank v.val) (blockRank (v.val + 1)))
    (adjacentLinks : ∀ (j k : Fin word.length) (u v : Fin m),
      RetainedCut columns j → RetainedCut columns k →
      chain.index j.castSucc ≠ chain.index j.succ → chain.index k.castSucc ≠ chain.index k.succ →
      j.val % 2 = k.val % 2 → u.val + 1 = v.val →
      chain.index (rightTunnelColumn word j) = u.succ →
      chain.index (leftTunnelColumn word k) = v.castSucc →
      (if chain.advance v.val then
        BelowTunnel (coordinateInterval (children u.succ).order.coord (rightTunnelColumn word j))
          (coordinateInterval (children u.succ).order.coord (leftTunnelColumn word k))
      else BelowTunnel (coordinateInterval (children u.succ).order.coord (leftTunnelColumn word k))
        (coordinateInterval (children u.succ).order.coord (rightTunnelColumn word j))) ∧
      ((blockRank u.val < blockRank v.val ∧ blockRank u.val < blockRank (v.val + 1)) ∨
        (blockRank v.val < blockRank u.val ∧ blockRank (v.val + 1) < blockRank u.val))) :
    ∃ order : PartialWallOrder first word.get columns,
      (∀ {p q}, p ∈ columns → q ∈ columns → GapOverlap x p q →
        height (gapRun word p) < height (gapRun word q) →
        InsideTunnel (coordinateInterval order.coord p) (coordinateInterval order.coord q)) ∧
      (∀ i, SameComparisons (chain.part i) order.coord (children i).order.coord) ∧
      ∀ i {p : Wall word.length}, p.2 ∈ chain.part i → ∀ parity,
        (children i).order.Exposed parity p →
        (∀ j k, RetainedCut columns j → j.val % 2 = parity →
          chain.index j.castSucc ≠ chain.index j.succ →
          chain.index (leftTunnelColumn word j) = (k : Fin m).castSucc →
          chain.index (rightTunnelColumn word j) = k.succ →
          (i ≠ k.castSucc ∧ i ≠ k.succ ∧
            ¬ BetweenWalls (blockRank k.val) (blockRank (k.val + 1)) (blockRank i.val)) ∨
          (i = k.castSucc ∧ ∀ a,
            if chain.advance k.val then (children i).order.coord p ≤
              (children i).order.coord (a, leftTunnelColumn word j)
            else (children i).order.coord (a, leftTunnelColumn word j) ≤ (children i).order.coord p) ∨
          (i = k.succ ∧ ∀ a,
            if chain.advance k.val then (children i).order.coord (a, rightTunnelColumn word j) ≤
              (children i).order.coord p
            else (children i).order.coord p ≤ (children i).order.coord (a, rightTunnelColumn word j))) →
        order.Exposed parity p := by
  obtain ⟨order,contains,compare,_,expose⟩ := chain.assemble_with_rank_comparisons drawing injective
    children blockRank distinct stepRank separatedLinks adjacentLinks
  exact ⟨order,contains,compare,expose⟩

end RayChainSections
namespace RayChainPartition

variable (chain : RayChainPartition first x columns m)

private theorem port_page {j : Fin word.length} (jm : RetainedCut columns j)
    (cross : chain.index j.castSucc ≠ chain.index j.succ) (k : Fin m)
    (inc : chain.index (leftTunnelColumn word j) = k.castSucc ∨
      chain.index (rightTunnelColumn word j) = k.succ) :
    j.val % 2 = (chain.phase + k.val) % 2 := by
  obtain ⟨l, _, left, right, _, parity, _⟩ := chain.contacts j jm cross
  have same : l = k := inc.elim
    (fun h => Fin.castSucc_injective _ (left.symm.trans h))
    (fun h => Fin.succ_injective _ (right.symm.trans h))
  exact same ▸ parity

/-- Concatenate the child orders in a ray-chain order. Child exposure at
joining ports handles internal links. Contacts on opposite folded sides
can share a child without a comparison between its two ports. -/
theorem assemble_with_rank_comparisons (drawing : WordDrawingOrder x height) (injective : Function.Injective height)
    (children : ∀ i, chain.ChildOrder height i)
    {needStart needFinish : Prop}
    (strip : RayChain.EndOrder m chain.advance needStart needFinish) :
    ∃ order : PartialWallOrder first word.get columns,
      (∀ {p q}, p ∈ columns → q ∈ columns → GapOverlap x p q →
        height (gapRun word p) < height (gapRun word q) →
        InsideTunnel (coordinateInterval order.coord p) (coordinateInterval order.coord q)) ∧
      (∀ i, SameComparisons (chain.part i) order.coord (children i).order.coord) ∧
      (∀ {p q : Wall word.length}, chain.index p.2 ≠ chain.index q.2 →
        (order.coord p < order.coord q ↔
          strip.rank (chain.index p.2).val < strip.rank (chain.index q.2).val)) ∧
      (∀ {p : Wall word.length} (_pm : p.2 ∈ chain.part 0) (_h : needStart),
        (children 0).order.Exposed ((chain.phase + 1) % 2) p →
        order.Exposed ((chain.phase + 1) % 2) p) ∧
      (∀ {p : Wall word.length} (_pm : p.2 ∈ chain.part (Fin.last m)) (_h : needFinish),
        (children (Fin.last m)).order.Exposed ((chain.phase + m) % 2) p →
        order.Exposed ((chain.phase + m) % 2) p) := by
  have separates (j k : Fin word.length) (u v : Fin m)
      (jm : RetainedCut columns j) (km : RetainedCut columns k)
      (jc : chain.sections.index j.castSucc ≠ chain.sections.index j.succ)
      (kc : chain.sections.index k.castSucc ≠ chain.sections.index k.succ)
      (side : j.val % 2 = k.val % 2) (distant : u.val + 1 < v.val ∨ v.val + 1 < u.val)
      (jl : chain.sections.index (leftTunnelColumn word j) = u.castSucc)
      (kl : chain.sections.index (leftTunnelColumn word k) = v.castSucc) :
      ¬ Alternates (strip.rank u.val) (strip.rank (u.val + 1)) (strip.rank v.val) (strip.rank (v.val + 1)) := by
    have jPage := chain.port_page jm jc u (Or.inl jl)
    have kPage := chain.port_page km kc v (Or.inl kl)
    exact strip.links u.isLt v.isLt (by omega) (by omega)
  let moved (i : Fin (m + 1)) : chain.sections.ChildOrder height i :=
    ⟨(children i).order, (children i).contains, (children i).exposed⟩
  obtain ⟨order,contains,compare,across,expose⟩ := chain.sections.assemble_with_rank_comparisons drawing injective moved
    strip.rank strip.distinct strip.step separates (by
      intro j k u v jm km jc kc side next jr kl
      have := chain.port_page jm jc u (Or.inr jr)
      have := chain.port_page km kc v (Or.inl kl)
      omega)
  refine ⟨order, contains, compare, across, ?_, ?_⟩
  · intro p pm required free
    apply expose 0 pm _ free
    intro j k kept same crosses left _
    have page := chain.port_page kept crosses k (Or.inl left)
    have parity : k.val % 2 = 1 := by omega
    refine Or.inl ⟨?_, ?_, strip.startFree required k.val k.isLt parity⟩
    · intro eq
      have val := congrArg Fin.val eq
      change 0 = k.val at val
      omega
    · intro eq
      have val := congrArg Fin.val eq
      change 0 = k.val + 1 at val
      omega
  · intro p pm required free
    apply expose (Fin.last m) pm _ free
    intro j k kept same crosses left _
    have page := chain.port_page kept crosses k (Or.inl left)
    have parity : k.val % 2 = m % 2 := by omega
    have bound := k.isLt
    refine Or.inl ⟨?_, ?_, strip.finishFree required k.val bound parity⟩
    · intro eq
      have val := congrArg Fin.val eq
      change m = k.val at val
      omega
    · intro eq
      have val := congrArg Fin.val eq
      change m = k.val + 1 at val
      omega

theorem assemble (drawing : WordDrawingOrder x height) (injective : Function.Injective height)
    (children : ∀ i, chain.ChildOrder height i)
    {needStart needFinish : Prop}
    (strip : RayChain.EndOrder m chain.advance needStart needFinish) :
    ∃ order : PartialWallOrder first word.get columns,
      (∀ {p q}, p ∈ columns → q ∈ columns → GapOverlap x p q →
        height (gapRun word p) < height (gapRun word q) →
        InsideTunnel (coordinateInterval order.coord p) (coordinateInterval order.coord q)) ∧
      (∀ i, SameComparisons (chain.part i) order.coord (children i).order.coord) ∧
      (∀ {p : Wall word.length} (_pm : p.2 ∈ chain.part 0) (_h : needStart),
        (children 0).order.Exposed ((chain.phase + 1) % 2) p →
        order.Exposed ((chain.phase + 1) % 2) p) ∧
      (∀ {p : Wall word.length} (_pm : p.2 ∈ chain.part (Fin.last m)) (_h : needFinish),
        (children (Fin.last m)).order.Exposed ((chain.phase + m) % 2) p →
        order.Exposed ((chain.phase + m) % 2) p) := by
  obtain ⟨order,contains,compare,_,start,finish⟩ :=
    chain.assemble_with_rank_comparisons drawing injective children strip
  exact ⟨order,contains,compare,start,finish⟩

end RayChainPartition

namespace RayChainSections

variable (chain : RayChainSections first x columns m)

/-- A child's exterior ports on the same folded side are ordered by the
direction of the port at the geometric right. -/
def ChildOrder.FacingPorts {i : Fin (m + 1)} (child : chain.ChildOrder height i) : Prop :=
  ∀ {j k : Fin word.length}, j.val % 2 = k.val % 2 →
    ¬ RetainedCut (chain.part i) j → ¬ RetainedCut (chain.part i) k →
    rightTunnelColumn word j ∈ chain.part i → leftTunnelColumn word k ∈ chain.part i →
    if RayStationStack.leftBelow first word k then
      BelowTunnel (coordinateInterval child.order.coord (rightTunnelColumn word j))
        (coordinateInterval child.order.coord (leftTunnelColumn word k))
    else BelowTunnel (coordinateInterval child.order.coord (leftTunnelColumn word k))
      (coordinateInterval child.order.coord (rightTunnelColumn word j))

/-- Facing ports of a child must be separated in the direction of
the right-hand contact when both contacts use the same folded side. -/
def AdjacentPortOrder (children : ∀ i, chain.ChildOrder height i) : Prop :=
  ∀ (j k : Fin word.length) (u v : Fin m),
    RetainedCut columns j → RetainedCut columns k →
    chain.index j.castSucc ≠ chain.index j.succ → chain.index k.castSucc ≠ chain.index k.succ →
    j.val % 2 = k.val % 2 → u.val + 1 = v.val →
    chain.index (rightTunnelColumn word j) = u.succ →
    chain.index (leftTunnelColumn word k) = v.castSucc →
    if chain.advance v.val then
      BelowTunnel (coordinateInterval (children u.succ).order.coord (rightTunnelColumn word j))
        (coordinateInterval (children u.succ).order.coord (leftTunnelColumn word k))
    else BelowTunnel (coordinateInterval (children u.succ).order.coord (leftTunnelColumn word k))
      (coordinateInterval (children u.succ).order.coord (rightTunnelColumn word j))

theorem adjacentPortOrder_of_facing (children : ∀ i, chain.ChildOrder height i)
    (facing : ∀ i, (children i).FacingPorts chain) : chain.AdjacentPortOrder children := by
  intro j k u v jm km jc kc side next enters exits
  have same : v.castSucc = u.succ := Fin.ext next.symm
  have crosses {j : Fin word.length} (different : chain.index j.castSucc ≠ chain.index j.succ) :
      ¬ RetainedCut (chain.part u.succ) j :=
    fun both => different ((chain.mem_part.mp both.1).2.trans (chain.mem_part.mp both.2).2.symm)
  have inside (l : Fin word.length) (mem : RetainedCut columns l) :
      rightTunnelColumn word l ∈ columns ∧ leftTunnelColumn word l ∈ columns := by
    cases h : goingRight word l.val <;>
      simp only [rightTunnelColumn, leftTunnelColumn, h, Bool.false_eq_true, ↓reduceIte] <;>
      exact ⟨by first | exact mem.1 | exact mem.2, by first | exact mem.1 | exact mem.2⟩
  obtain ⟨w, _, left, _, _, direction⟩ := chain.contacts k km kc
  have contact : w = v := Fin.ext (congrArg (fun i : Fin (m + 1) => i.val) (left.symm.trans exits))
  rw [contact] at direction
  rw [← direction]
  exact facing u.succ side (crosses jc) (crosses kc)
    (chain.mem_part.mpr ⟨(inside j jm).1, enters⟩)
    (chain.mem_part.mpr ⟨(inside k km).2, exits.trans same⟩)

/-- Peeling the blocks from the geometric left yields a wall order
even when successive contacts share a folded side, provided their
shared child orders the facing ports. The first child can expose a
port on any side absent from its first contact. -/
theorem assemble_left_peeling (drawing : WordDrawingOrder x height) (injective : Function.Injective height)
    (children : ∀ i, chain.ChildOrder height i)
    (adjacent : chain.AdjacentPortOrder children) :
    ∃ order : PartialWallOrder first word.get columns,
      (∀ {p q}, p ∈ columns → q ∈ columns → GapOverlap x p q →
        height (gapRun word p) < height (gapRun word q) →
        InsideTunnel (coordinateInterval order.coord p) (coordinateInterval order.coord q)) ∧
      (∀ i, SameComparisons (chain.part i) order.coord (children i).order.coord) ∧
      (∀ {p : Wall word.length}, p.2 ∈ chain.part 0 → ∀ parity,
        (children 0).order.Exposed parity p →
        (∀ j, RetainedCut columns j → j.val % 2 = parity →
          chain.index j.castSucc ≠ chain.index j.succ →
          chain.index (leftTunnelColumn word j) = 0 → ∀ a,
          if chain.advance 0 then (children 0).order.coord p ≤
            (children 0).order.coord (a, leftTunnelColumn word j)
          else (children 0).order.coord (a, leftTunnelColumn word j) ≤ (children 0).order.coord p) →
        order.Exposed parity p) ∧
      ∀ {p : Wall word.length}, p.2 ∈ chain.part (Fin.last m) → ∀ parity,
        (children (Fin.last m)).order.Exposed parity p →
        (∀ j k, RetainedCut columns j → j.val % 2 = parity →
          chain.index j.castSucc ≠ chain.index j.succ →
          chain.index (leftTunnelColumn word j) = (k : Fin m).castSucc →
          k.val + 1 < m ∧ chain.advance k.val = chain.advance (k.val + 1)) →
        order.Exposed parity p := by
  let direction (n : Fin m) := chain.advance n.val
  let rank (n : Nat) := if h : n ≤ m then (stripRank direction ⟨n, Nat.lt_succ_of_le h⟩).val else 0
  have rankAt (n : Nat) (h : n ≤ m) :
      rank n = (stripRank direction ⟨n, Nat.lt_succ_of_le h⟩).val := dite_eq_left h
  have distinct {i j : Nat} (hi : i ≤ m) (hj : j ≤ m) (same : rank i = rank j) : i = j := by
    rw [rankAt i hi, rankAt j hj] at same
    exact congrArg Fin.val (stripRank_injective direction (Fin.ext same))
  have comp {i j : Nat} (before : i < j) (bound : j ≤ m) :
      rank i < rank j ↔ chain.advance i = true := by
    rw [rankAt i (before.le.trans bound), rankAt j bound]
    exact stripRank_lt_of_lt direction before (before.trans_le bound)
  have cmp {i j : Nat} (before : i < j) (bound : j ≤ m) :
      if chain.advance i then rank i < rank j else rank j < rank i := by
    by_cases dir : chain.advance i = true
    · exact ite_eq_left dir ▸ (comp before bound).mpr dir
    · simp only [dir, Bool.false_eq_true, ite_false]
      exact lt_of_le_of_ne (Nat.le_of_not_gt (fun h => dir ((comp before bound).mp h)))
        (fun h => before.ne (distinct (before.le.trans bound) bound h.symm))
  have step (k : Nat) (bound : k < m) :
      if chain.advance k then rank k < rank (k + 1) else rank (k + 1) < rank k :=
    cmp (Nat.lt_succ_self _) bound
  have separate (u v : Fin m) (apart : u.val + 1 < v.val ∨ v.val + 1 < u.val) :
      ¬ Alternates (rank u.val) (rank (u.val + 1)) (rank v.val) (rank (v.val + 1)) := by
    have early (i j : Fin m) (before : i.val + 1 < j.val) :
        ¬ Alternates (rank i.val) (rank (i.val + 1)) (rank j.val) (rank (j.val + 1)) := by
      have a := cmp (i.val.lt_succ_self.trans before) (Nat.le_of_lt j.isLt)
      have b : if chain.advance i.val then rank i.val < rank (j.val + 1) else rank (j.val + 1) < rank i.val :=
        cmp ((i.val.lt_succ_self.trans before).trans (Nat.lt_succ_self _)) j.isLt
      have c := cmp before (Nat.le_of_lt j.isLt)
      have d : if chain.advance (i.val + 1) then rank (i.val + 1) < rank (j.val + 1)
          else rank (j.val + 1) < rank (i.val + 1) :=
        cmp (before.trans (Nat.lt_succ_self _)) j.isLt
      cases di : chain.advance i.val <;> cases di' : chain.advance (i.val + 1) <;>
        simp only [di,di',Bool.false_eq_true,↓reduceIte] at a b c d <;>
        simp only [Alternates,Nat.min_def,Nat.max_def] <;>
        split <;> split <;> omega
    exact apart.elim (early u v) (fun h cross => early v u h (Or.symm cross))
  obtain ⟨order,contains,compare,expose⟩ := chain.assemble drawing injective children rank
    distinct step (fun _ _ u v _ _ _ _ _ apart _ _ => separate u v apart) (by
      intro j k u v jm km jc kc same next jr kl
      refine ⟨adjacent j k u v jm km jc kc same next jr kl,?_⟩
      have before : u.val < v.val := next ▸ Nat.lt_succ_self u.val
      have lo := cmp before (Nat.le_of_lt v.isLt)
      have hi := cmp (before.trans (Nat.lt_succ_self _)) v.isLt
      cases dir : chain.advance u.val
      · exact Or.inr ⟨by simpa only [dir, Bool.false_eq_true, ↓reduceIte] using lo,
          by simpa only [dir, Bool.false_eq_true, ↓reduceIte] using hi⟩
      · exact Or.inl ⟨by simpa only [dir, ↓reduceIte] using lo,
          by simpa only [dir, ↓reduceIte] using hi⟩)
  refine ⟨order, contains, compare, ?_, ?_⟩
  · intro p mem parity free contact
    apply expose 0 mem parity free
    intro j k kept side crosses left _
    by_cases zero : k.val = 0
    · have first : k.castSucc = 0 := Fin.ext zero
      refine Or.inr (Or.inl ⟨first.symm, ?_⟩)
      rw [zero]
      exact contact j kept side crosses (left.trans first)
    have positive : 0 < k.val := Nat.pos_of_ne_zero zero
    have a := cmp positive (Nat.le_of_lt k.isLt)
    have b : if chain.advance 0 then rank 0 < rank (k.val + 1) else rank (k.val + 1) < rank 0 :=
      cmp (positive.trans (Nat.lt_succ_self _)) k.isLt
    refine Or.inl ⟨?_, ?_, ?_⟩
    · intro eq
      exact positive.ne' (congrArg Fin.val eq).symm
    · intro eq
      have q := congrArg Fin.val eq
      change 0 = k.val + 1 at q
      omega
    · change ¬ BetweenWalls (rank k.val) (rank (k.val + 1)) (rank 0)
      cases dir : chain.advance 0 <;>
        simp only [dir,Bool.false_eq_true,↓reduceIte] at a b <;>
        unfold BetweenWalls <;> omega
  · intro p mem parity free avoids
    apply expose (Fin.last m) mem parity free
    intro j k kept side crosses left right
    obtain ⟨prior,agree⟩ := avoids j k kept side crosses left
    have a := cmp (k.val.lt_succ_self.trans prior) (Nat.le_refl m)
    have b := cmp prior (Nat.le_refl m)
    rw [agree] at a
    refine Or.inl ⟨?_, ?_, ?_⟩
    · intro eq
      have q : m = k.val := congrArg Fin.val eq
      omega
    · intro eq
      have q : m = k.val + 1 := congrArg Fin.val eq
      omega
    · change ¬ BetweenWalls (rank k.val) (rank (k.val + 1)) (rank m)
      cases dir : chain.advance (k.val + 1) <;>
        simp only [dir,Bool.false_eq_true,↓reduceIte] at a b <;>
        unfold BetweenWalls <;> omega

end RayChainSections

end MapFolding.ComponentAssembly
