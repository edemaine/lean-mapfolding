import MapFolding.ComponentLocalOrders
import MapFolding.RayChainOrder

/-! Assemble retained components whose ray interfaces form a chain.
The chain orders layer blocks, while each component orders its own walls. -/

namespace MapFolding.ComponentAssembly

open GluingCandidate RayDiagram StackAssembly TunnelInsertion TunnelWallOrder

variable {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
variable {first : Bool} {columns : Finset (Gap word)} {m : Nat}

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

/-- Concatenate the child orders in a ray-chain order. Child exposure at
joining ports handles internal links. Parity separates the two contacts
of each child, and the chain order handles all other pairs of contacts. -/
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
  let coord := chain.assembleCoord children strip.rank
  let group (p : Wall word.length) := chain.index p.2
  let rank (p : Wall word.length) := strip.rank (group p).val
  have fromRank {p q : Wall word.length} : rank p < rank q → coord p < coord q :=
    chain.assembleCoord_lt_of_rank_lt children
  have ranksDistinct {p q : Wall word.length} (apart : group p ≠ group q) : rank p ≠ rank q := by
    intro eq
    apply apart
    apply Fin.ext
    exact strip.distinct (Nat.le_of_lt_succ (group p).isLt) (Nat.le_of_lt_succ (group q).isLt) eq
  have across {p q : Wall word.length} (apart : rank p ≠ rank q) : coord p < coord q ↔ rank p < rank q :=
    chain.assembleCoord_lt_iff children strip.distinct (fun eq => apart (congrArg (fun i : Fin (m + 1) => strip.rank i.val) eq))
  have compare (i : Fin (m + 1)) : SameComparisons (chain.part i) coord (children i).order.coord :=
    chain.assembleCoord_same children strip.rank i
  let child (i : Fin (m + 1)) := (children i).order.reindex coord (compare i)
  have within {p : Gap word} (mem : p ∈ columns) : p ∈ chain.part (chain.index p) :=
    chain.mem_part.mpr ⟨mem, rfl⟩
  have keptIn {j : Fin word.length} (mem : RetainedCut columns j)
      (same : chain.index j.castSucc = chain.index j.succ) :
      RetainedCut (chain.part (chain.index j.castSucc)) j :=
    ⟨within mem.1, chain.mem_part.mpr ⟨mem.2, same.symm⟩⟩
  have below {p q : Gap word} (cmp : strip.rank (chain.index p).val < strip.rank (chain.index q).val) :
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
    obtain ⟨u, jRay, jl, jr, jX, jSide, jDir⟩ := chain.contacts j jm jCross
    obtain ⟨v, kRay, kl, kr, kX, kSide, _⟩ := chain.contacts k km kCross
    by_cases same : u = v
    · subst v
      apply same_contact_noncrossing drawing injective ne jRay kRay (jX.trans kX.symm)
        (fun pm qm ov low => contains pm qm ov low) ordered jm km _ a b
      have step := strip.step u.val u.isLt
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
    have apart : u.val ≠ v.val := fun eq => same (Fin.ext eq)
    have parity : u.val % 2 = v.val % 2 := by omega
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
          strip.links u.isLt v.isLt apart parity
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
      · obtain ⟨k, ray, left, right, _, _, dir⟩ := chain.contacts j mem same
        apply RayStationStack.step_of_ray_order first ray
        have step := strip.step k.val k.isLt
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
      (safe : ∀ k : Fin m, (chain.phase + k.val) % 2 = parity →
        i ≠ k.castSucc ∧ i ≠ k.succ ∧
          ¬ BetweenWalls (strip.rank k.val) (strip.rank (k.val + 1)) (strip.rank i.val)) :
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
    · obtain ⟨k, ray, left, right, _, kSide, _⟩ := chain.contacts j kept same
      obtain ⟨notLeft, notRight, between⟩ := safe k (kSide.symm.trans side)
      let L : Wall word.length := (if goingRight word j.val then a else !a, leftTunnelColumn word j)
      let R : Wall word.length := (!L.1, rightTunnelColumn word j)
      have leftAt : group L = k.castSucc := left
      have rightAt : group R = k.succ := right
      have pl := ranksDistinct (p := p) (q := L) (by rwa [here, leftAt])
      have pr := ranksDistinct (p := p) (q := R) (by rwa [here, rightAt])
      have free : ¬ BetweenWalls (coord L) (coord R) (coord p) := by
        unfold BetweenWalls
        rw [across pl.symm, across pl, across pr.symm, across pr]
        simpa only [BetweenWalls, rank, leftAt, rightAt, here, Fin.val_castSucc, Fin.val_succ] using between
      have ends := endpoint_pair ray a
      change ((link word.get j a).1 = L ∧ (link word.get j a).2 = R) ∨ _ at ends
      change ¬ BetweenWalls (coord (link word.get j a).1) (coord (link word.get j a).2) (coord p)
      rcases ends with ⟨atL, atR⟩ | ⟨atR, atL⟩ <;>
        rw [atL, atR] <;> simpa only [BetweenWalls, or_comm, L, R] using free
  refine ⟨assembly, contains, compare, ?_, ?_⟩
  · intro p pm required free
    apply expose 0 pm free
    intro k same
    have parity : k.val % 2 = 1 := by omega
    refine ⟨?_, ?_, strip.startFree required k.val k.isLt parity⟩
    · intro eq
      have val := congrArg Fin.val eq
      change 0 = k.val at val
      omega
    · intro eq
      have val := congrArg Fin.val eq
      change 0 = k.val + 1 at val
      omega
  · intro p pm required free
    apply expose (Fin.last m) pm free
    intro k same
    have parity : k.val % 2 = m % 2 := by omega
    have bound := k.isLt
    refine ⟨?_, ?_, strip.finishFree required k.val bound parity⟩
    · intro eq
      have val := congrArg Fin.val eq
      change m = k.val at val
      omega
    · intro eq
      have val := congrArg Fin.val eq
      change m = k.val + 1 at val
      omega

end RayChainPartition
end MapFolding.ComponentAssembly
