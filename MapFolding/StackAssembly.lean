import MapFolding.ConeStack
import MapFolding.TunnelLinkOrder

/-! Joining two rank orders in consecutive blocks. Internal links stay
on their original sides. A joining link needs an exposed endpoint in
each block, and joining links on the same folded side nest in reverse
endpoint order. -/

namespace MapFolding

namespace StackAssembly

variable {α : Type*} {bound : Nat}

/-- The second block follows the first, preserving ranks within each. -/
def coordinate (upper : α → Bool) (rank : α → Fin bound) (p : α) : Nat :=
  if upper p then bound + (rank p).val else (rank p).val

private theorem coordinate_lt_within {upper : α → Bool} {rank : α → Fin bound}
    {a b : α} (same : upper a = upper b) :
    coordinate upper rank a < coordinate upper rank b ↔ rank a < rank b := by
  unfold coordinate
  rw [same]
  cases upper b <;> simp

private theorem coordinate_lt_across {upper : α → Bool} {rank : α → Fin bound}
    {a b : α} (low : upper a = false) (high : upper b = true) :
    coordinate upper rank a < coordinate upper rank b := by
  have h := (rank a).isLt
  simp only [coordinate, low, high, Bool.false_eq_true, ↓reduceIte]
  omega

/-- Alternation depends only on comparisons of the endpoint ranks. -/
theorem alternates_of_comparisons {f g : α → Nat}
    (compare : ∀ a b, f a < f b ↔ g a < g b) (a b c d : α) :
    Alternates (f a) (f b) (f c) (f d) ↔ Alternates (g a) (g b) (g c) (g d) := by
  have le (x y : α) : f x ≤ f y ↔ g x ≤ g y := by
    simpa only [not_lt] using not_congr (compare y x)
  by_cases ab : f a ≤ f b <;> by_cases cd : f c ≤ f d <;>
    simp only [Alternates, Nat.min_def, Nat.max_def, ab, cd, ← le, ↓reduceIte] <;>
    simp only [compare]

/-- Noncrossing of two links inside the same block depends only on the
orders already given in that block. -/
theorem alternates_iff_within {upper : α → Bool} {rank : α → Fin bound}
    {a b c d : α} (ab : upper a = upper b) (ac : upper a = upper c) (ad : upper a = upper d) :
    Alternates (coordinate upper rank a) (coordinate upper rank b)
        (coordinate upper rank c) (coordinate upper rank d) ↔
      Alternates (rank a).val (rank b).val (rank c).val (rank d).val := by
  cases high : upper a <;>
    simp [coordinate, ← ab, ← ac, ← ad, high]
  exact (alternates_of_comparisons (fun (x y : α) =>
    show bound + (rank x).val < bound + (rank y).val ↔ (rank x).val < (rank y).val by omega) a b c d)

/-- Internal links in different blocks are separated. -/
theorem noncrossing_disjoint_blocks {upper : α → Bool} {rank : α → Fin bound}
    {a b c d : α} (ab : upper a = upper b) (cd : upper c = upper d) (ac : upper a ≠ upper c) :
    ¬ Alternates (coordinate upper rank a) (coordinate upper rank b)
        (coordinate upper rank c) (coordinate upper rank d) := by
  have ha := (rank a).isLt
  have hb := (rank b).isLt
  have hc := (rank c).isLt
  have hd := (rank d).isLt
  cases left : upper a <;> cases right : upper c <;>
    simp [coordinate, ← ab, ← cd, left, right] at ac ⊢ <;> unfold Alternates <;> omega

/-- A joining link avoids an internal link exactly when its endpoint
in that block is outside the interior of the internal link. -/
theorem noncrossing_join_internal_iff {upper : α → Bool} {rank : α → Fin bound}
    {a b c d : α} (ab : upper a ≠ upper b) (ac : upper a = upper c) (ad : upper a = upper d) :
    ¬ Alternates (coordinate upper rank a) (coordinate upper rank b)
        (coordinate upper rank c) (coordinate upper rank d) ↔
      ¬ TunnelWallOrder.BetweenWalls (rank c).val (rank d).val (rank a).val := by
  have ha := (rank a).isLt
  have hb := (rank b).isLt
  have hc := (rank c).isLt
  have hd := (rank d).isLt
  cases left : upper a <;> cases right : upper b <;>
    simp [coordinate, ← ac, ← ad, left, right] at ab ⊢ <;>
    unfold Alternates TunnelWallOrder.BetweenWalls <;> omega

/-- Two joining links, each listed from the first block to the
second, cross exactly when the endpoint orders agree. -/
theorem alternates_join_iff {upper : α → Bool} {rank : α → Fin bound}
    {a b c d : α} (ha : upper a = false) (hb : upper b = true)
    (hc : upper c = false) (hd : upper d = true) :
    Alternates (coordinate upper rank a) (coordinate upper rank b)
        (coordinate upper rank c) (coordinate upper rank d) ↔
      (rank a < rank c ∧ rank b < rank d) ∨ (rank c < rank a ∧ rank d < rank b) := by
  have aBound := (rank a).isLt
  have cBound := (rank c).isLt
  simp only [coordinate, ha, hb, hc, hd, Alternates, Fin.lt_def, Bool.false_eq_true, ↓reduceIte]
  omega

private theorem alternates_swap_first (a b c d : Nat) :
    Alternates a b c d ↔ Alternates b a c d := by
  simp only [Alternates, min_comm a b, max_comm a b]

private theorem alternates_swap_second (a b c d : Nat) :
    Alternates a b c d ↔ Alternates a b d c := by
  simp only [Alternates, min_comm c d, max_comm c d]

private theorem alternates_swap_links (a b c d : Nat) :
    Alternates a b c d ↔ Alternates c d a b := by
  exact or_comm

section WallLinks

variable {n : Nat} {word : Fin n → Junction}

abbrev Wall (n : Nat) := Bool × Fin (n + 1)

abbrev WallRanks (n : Nat) := Wall n → Fin (2 * (n + 1))

/-- A wall link across a vertical cut. -/
def link (word : Fin n → Junction) (j : Fin n) (wall : Bool) : Wall n × Wall n :=
  ((wall, j.castSucc), (wall ^^ (word j).switchWalls, j.succ))

/-- List a joining link's endpoint in the first block before its
endpoint in the second block. -/
def joiningEnds (upper : Fin (n + 1) → Bool) (edge : Wall n × Wall n) : Wall n × Wall n :=
  if upper edge.1.2 then (edge.2, edge.1) else edge

def joinsBlocks (upper : Fin (n + 1) → Bool) (j : Fin n) : Prop :=
  upper j.castSucc ≠ upper j.succ

def linkCrosses (rank : Wall n → Nat) (a b : Wall n × Wall n) : Prop :=
  Alternates (rank a.1) (rank a.2) (rank b.1) (rank b.2)

variable (upper : Fin (n + 1) → Bool) (rank : WallRanks n)

/-- The combined coordinate of each wall. Columns stay in one block. -/
def wallCoordinate (p : Wall n) : Nat := coordinate (upper ∘ Prod.snd) rank p

/-- The combined order agrees with the component order within a block. -/
theorem wallCoordinate_lt_within {a b : Wall n} (same : upper a.2 = upper b.2) :
    wallCoordinate upper rank a < wallCoordinate upper rank b ↔ rank a < rank b :=
  coordinate_lt_within same

/-- Every wall in the first block lies below every wall in the second. -/
theorem wallCoordinate_lt_across {a b : Wall n} (low : upper a.2 = false) (high : upper b.2 = true) :
    wallCoordinate upper rank a < wallCoordinate upper rank b :=
  coordinate_lt_across low high

private theorem joiningEnds_blocks {j : Fin n} (joins : joinsBlocks upper j) (p : Bool) :
    upper (joiningEnds upper (link word j p)).1.2 = false ∧
      upper (joiningEnds upper (link word j p)).2.2 = true := by
  unfold joinsBlocks at joins
  cases left : upper j.castSucc <;> cases right : upper j.succ <;> simp [joiningEnds, link, left, right] at joins ⊢

private theorem linkCrosses_joiningEnds (f : Wall n → Nat) (a b : Wall n × Wall n) :
    linkCrosses f a b ↔ linkCrosses f (joiningEnds upper a) (joiningEnds upper b) := by
  unfold linkCrosses joiningEnds
  cases upper a.1.2 <;> cases upper b.1.2 <;>
    simp [Alternates, min_comm, max_comm]

private theorem linkCrosses_symm (f : Wall n → Nat) (a b : Wall n × Wall n) :
    linkCrosses f a b ↔ linkCrosses f b a :=
  alternates_swap_links ..

private def joiningPort (joins : Wall n × Wall n) (inUpper : Bool) : Wall n :=
  if inUpper then joins.2 else joins.1

/-- An internal link stays clear of the port of a joining link in its
own block. -/
def PortExposed (joined internal : Wall n × Wall n) : Prop :=
  let port := joiningPort (joiningEnds upper joined) (upper internal.1.2)
  ¬ TunnelWallOrder.BetweenWalls (rank internal.1).val (rank internal.2).val (rank port).val

theorem join_internal_noncrossing_iff_exposed {j k : Fin n}
    (joined : joinsBlocks upper j) (internal : ¬ joinsBlocks upper k) (a b : Bool) :
    ¬ linkCrosses (wallCoordinate upper rank) (link word j a) (link word k b) ↔
      PortExposed upper rank (link word j a) (link word k b) := by
  obtain ⟨low, high⟩ := joiningEnds_blocks (word := word) upper joined a
  let jEnds := joiningEnds upper (link word j a)
  let kEnds := link word k b
  have inBlock : upper kEnds.1.2 = upper kEnds.2.2 := not_not.mp internal
  have reorder : linkCrosses (wallCoordinate upper rank) (link word j a) kEnds ↔
      linkCrosses (wallCoordinate upper rank) jEnds kEnds := by
    unfold jEnds joiningEnds linkCrosses
    cases upper (link word j a).1.2 <;> simp [alternates_swap_first]
  rw [reorder]
  change ¬ Alternates (wallCoordinate upper rank jEnds.1) (wallCoordinate upper rank jEnds.2)
      (wallCoordinate upper rank kEnds.1) (wallCoordinate upper rank kEnds.2) ↔
    ¬ TunnelWallOrder.BetweenWalls (rank kEnds.1).val (rank kEnds.2).val
      (rank (joiningPort jEnds (upper kEnds.1.2))).val
  by_cases kBlock : upper kEnds.1.2 = true
  · have aEnd : upper jEnds.2.2 = upper kEnds.1.2 := high.trans kBlock.symm
    have different : upper jEnds.2.2 ≠ upper jEnds.1.2 := by simp [jEnds, low, high]
    rw [show joiningPort jEnds (upper kEnds.1.2) = jEnds.2 by simp [joiningPort, kBlock],
      alternates_swap_first]
    exact noncrossing_join_internal_iff (upper := upper ∘ Prod.snd) (rank := rank) different aEnd (aEnd.trans inBlock)
  · have kLow : upper kEnds.1.2 = false := Bool.eq_false_iff.mpr kBlock
    have aEnd : upper jEnds.1.2 = upper kEnds.1.2 := low.trans kLow.symm
    have different : upper jEnds.1.2 ≠ upper jEnds.2.2 := by simp [jEnds, low, high]
    rw [show joiningPort jEnds (upper kEnds.1.2) = jEnds.1 by simp [joiningPort, kLow]]
    exact noncrossing_join_internal_iff (upper := upper ∘ Prod.snd) (rank := rank) different aEnd (aEnd.trans inBlock)

/-- After listing each joining link from the first block to the
second, its endpoints must occur in reverse order across the blocks. -/
def JoiningLinksNoncrossing (a b : Wall n × Wall n) : Prop :=
  let p := joiningEnds upper a
  let q := joiningEnds upper b
  ¬ ((rank p.1 < rank q.1 ∧ rank p.2 < rank q.2) ∨
    (rank q.1 < rank p.1 ∧ rank q.2 < rank p.2))

theorem joining_links_noncrossing_iff {j k : Fin n}
    (joinsJ : joinsBlocks upper j) (joinsK : joinsBlocks upper k) (p q : Bool) :
    ¬ linkCrosses (wallCoordinate upper rank) (link word j p) (link word k q) ↔
      JoiningLinksNoncrossing upper rank (link word j p) (link word k q) := by
  obtain ⟨jLow, jHigh⟩ := joiningEnds_blocks (word := word) upper joinsJ p
  obtain ⟨kLow, kHigh⟩ := joiningEnds_blocks (word := word) upper joinsK q
  rw [linkCrosses_joiningEnds upper]
  exact not_congr (alternates_join_iff (rank := rank) jLow jHigh kLow kHigh)

/-- Conditions at the boundary of two rank blocks. Each joining link
needs an exposed endpoint in each block. Joining links on the same
side have nonalternating endpoints across the two blocks. -/
structure LinkConditions (word : Fin n → Junction) (upper : Fin (n + 1) → Bool) (rank : WallRanks n) : Prop where
  internal : ∀ (j k : Fin n), j ≠ k → j.val % 2 = k.val % 2 →
    ¬ joinsBlocks upper j → ¬ joinsBlocks upper k → upper j.castSucc = upper k.castSucc →
    ∀ a b, ¬ linkCrosses (fun p => (rank p).val) (link word j a) (link word k b)
  exposed : ∀ (j k : Fin n), j.val % 2 = k.val % 2 → joinsBlocks upper j → ¬ joinsBlocks upper k →
    ∀ a b, PortExposed upper rank (link word j a) (link word k b)
  joining : ∀ (j k : Fin n), j ≠ k → j.val % 2 = k.val % 2 → joinsBlocks upper j → joinsBlocks upper k →
    ∀ a b, JoiningLinksNoncrossing upper rank (link word j a) (link word k b)

private theorem internal_links_within {j k : Fin n}
    (internalJ : ¬ joinsBlocks upper j) (internalK : ¬ joinsBlocks upper k)
    (same : upper j.castSucc = upper k.castSucc) (a b : Bool) :
    linkCrosses (wallCoordinate upper rank) (link word j a) (link word k b) ↔
      linkCrosses (fun p => (rank p).val) (link word j a) (link word k b) := by
  have left : upper j.castSucc = upper j.succ := not_not.mp internalJ
  have right : upper k.castSucc = upper k.succ := not_not.mp internalK
  exact alternates_iff_within (rank := rank) (upper := upper ∘ Prod.snd)
    (a := (link word j a).1) (b := (link word j a).2) (c := (link word k b).1) (d := (link word k b).2)
    left same (same.trans right)

/-- The three boundary conditions are equivalent to noncrossing of
all same-side links after stacking the blocks. -/
theorem linkConditions_iff (word : Fin n → Junction) :
    LinkConditions word upper rank ↔
      ∀ (j k : Fin n), j ≠ k → j.val % 2 = k.val % 2 → ∀ a b,
        ¬ linkCrosses (wallCoordinate upper rank) (link word j a) (link word k b) := by
  constructor
  · intro conditions j k different parity a b
    by_cases joinedJ : joinsBlocks upper j <;> by_cases joinedK : joinsBlocks upper k
    · exact (joining_links_noncrossing_iff upper rank joinedJ joinedK a b).mpr
        (conditions.joining j k different parity joinedJ joinedK a b)
    · exact (join_internal_noncrossing_iff_exposed upper rank joinedJ joinedK a b).mpr
        (conditions.exposed j k parity joinedJ joinedK a b)
    · rw [linkCrosses_symm]
      exact (join_internal_noncrossing_iff_exposed upper rank joinedK joinedJ b a).mpr
        (conditions.exposed k j parity.symm joinedK joinedJ b a)
    · by_cases same : upper j.castSucc = upper k.castSucc
      · exact not_congr (internal_links_within upper rank joinedJ joinedK same a b) |>.mpr
          (conditions.internal j k different parity joinedJ joinedK same a b)
      · exact noncrossing_disjoint_blocks (rank := rank) (upper := upper ∘ Prod.snd)
          (a := (link word j a).1) (b := (link word j a).2) (c := (link word k b).1) (d := (link word k b).2)
          (not_not.mp joinedJ) (not_not.mp joinedK) same
  · intro links
    refine ⟨?_, ?_, ?_⟩
    · intro j k diff parity left right same a b
      exact (not_congr (internal_links_within upper rank left right same a b)).mp (links j k diff parity a b)
    · intro j k parity joined internal a b
      have different : j ≠ k := fun eq => internal (eq ▸ joined)
      exact (join_internal_noncrossing_iff_exposed upper rank joined internal a b).mp
        (links j k different parity a b)
    · intro j k diff parity left right a b
      exact (joining_links_noncrossing_iff upper rank left right a b).mp (links j k diff parity a b)

/-- A tunnel interval in the stack of the two blocks. -/
def joinedInterval (i : Fin (n + 1)) : Nat × Nat :=
  (wallCoordinate upper rank (false, i), wallCoordinate upper rank (true, i))

private theorem wallCoordinate_injective (ordered : ∀ i, rank (false, i) < rank (true, i))
    (laminar : ∀ {i j}, i ≠ j → upper i = upper j → LaminarTunnels (wallInterval rank i) (wallInterval rank j)) :
    Function.Injective (wallCoordinate upper rank) := by
  rintro ⟨u, i⟩ ⟨v, j⟩ eq
  by_cases sameBlock : upper i = upper j
  · have within : rank (u, i) = rank (v, j) := by
      have ab := wallCoordinate_lt_within upper rank (a := (u, i)) (b := (v, j)) sameBlock
      have ba := wallCoordinate_lt_within upper rank (a := (v, j)) (b := (u, i)) sameBlock.symm
      rw [eq] at ab ba
      apply Fin.ext
      simp only [Fin.lt_def] at ab ba
      omega
    by_cases same : i = j
    · subst j
      have order := ordered i
      cases u <;> cases v <;> simp_all
    · have ne := (laminar same sameBlock).wall_ne (ordered i) (ordered j) u v
      cases u <;> cases v <;> exact (ne (congrArg Fin.val within)).elim
  · cases iBlock : upper i <;> cases jBlock : upper j <;> simp [iBlock, jBlock] at sameBlock
    · exact ((wallCoordinate_lt_across (a := (u, i)) (b := (v, j)) upper rank iBlock jBlock).ne eq).elim
    · exact ((wallCoordinate_lt_across (a := (v, j)) (b := (u, i)) upper rank jBlock iBlock).ne eq.symm).elim

/-- The tunnel interval given by arbitrary wall coordinates. -/
def coordinateInterval (coord : Wall n → Nat) (i : Fin (n + 1)) : Nat × Nat :=
  (coord (false, i), coord (true, i))

/-- Compress wall coordinates that satisfy the order, nesting, and link
conditions to the consecutive ranks of a stack. -/
theorem exists_wall_order_of_coordinates {first : Bool} {word : Fin n → Junction}
    (coord : Wall n → Nat) (injective : Function.Injective coord)
    (ordered : ∀ i, coord (false, i) < coord (true, i))
    (laminar : ∀ {i j}, i ≠ j → LaminarTunnels (coordinateInterval coord i) (coordinateInterval coord j))
    (step : ∀ j, TunnelStep (word j) (tunnelPhase first word j.castSucc)
      (coordinateInterval coord j.castSucc) (coordinateInterval coord j.succ))
    (links : ∀ (j k : Fin n), j ≠ k → j.val % 2 = k.val % 2 → ∀ a b,
      ¬ linkCrosses coord (link word j a) (link word k b)) :
    ∃ layout : TunnelWallOrder first word, ∀ a b, layout.wallRank a < layout.wallRank b ↔ coord a < coord b := by
  obtain ⟨joined, distinct, compare⟩ := exists_rank_of_coordinates
    (n := 2 * (n + 1)) (by simp [Wall, Fintype.card_prod]) injective
  have cmp (a b : Wall n) : (joined a).val < (joined b).val ↔ coord a < coord b := compare a b
  have below (i j : Fin (n + 1)) : BelowTunnel (wallInterval joined i) (wallInterval joined j) ↔
      BelowTunnel (coordinateInterval coord i) (coordinateInterval coord j) := by
    simp only [BelowTunnel, wallInterval, coordinateInterval, cmp]
  have inside (i j : Fin (n + 1)) : InsideTunnel (wallInterval joined i) (wallInterval joined j) ↔
      InsideTunnel (coordinateInterval coord i) (coordinateInterval coord j) := by
    simp only [InsideTunnel, wallInterval, coordinateInterval, cmp]
  refine ⟨⟨joined, distinct, fun i => (compare _ _).mpr (ordered i), ?_, ?_, ?_⟩, compare⟩
  · intro i j ne
    simpa only [LaminarTunnels, below, inside] using laminar (i := i) (j := j) ne
  · intro j
    cases letter : word j <;> cases phase : tunnelPhase first word j.castSucc <;>
      simpa only [letter, phase, TunnelStep, inside, below] using step j
  · intro j k diff parity a b
    exact (not_congr (alternates_of_comparisons cmp _ _ _ _)).mpr (links j k diff parity a b)

/-- Assemble two wall orders into a full stack. The ranks within each
block are preserved, and the first block lies below the second. -/
theorem exists_joined_wall_order {first : Bool} {word : Fin n → Junction}
    (ordered : ∀ i, rank (false, i) < rank (true, i))
    (laminar : ∀ {i j}, i ≠ j → upper i = upper j → LaminarTunnels (wallInterval rank i) (wallInterval rank j))
    (step : ∀ j, TunnelStep (word j) (tunnelPhase first word j.castSucc)
      (joinedInterval upper rank j.castSucc) (joinedInterval upper rank j.succ))
    (links : LinkConditions word upper rank) :
    ∃ layout : TunnelWallOrder first word, ∀ a b,
      layout.wallRank a < layout.wallRank b ↔ wallCoordinate upper rank a < wallCoordinate upper rank b := by
  refine exists_wall_order_of_coordinates (wallCoordinate upper rank)
    (wallCoordinate_injective upper rank ordered laminar) ?_ ?_ step
    ((linkConditions_iff upper rank word).mp links)
  · intro i
    exact (wallCoordinate_lt_within upper rank (a := (false, i)) (b := (true, i)) rfl).mpr (ordered i)
  · intro i j ne
    by_cases same : upper i = upper j
    · have cmp (a b : Bool) := wallCoordinate_lt_within upper rank (a := (a, i)) (b := (b, j)) same
      have rev (a b : Bool) := wallCoordinate_lt_within upper rank (a := (a, j)) (b := (b, i)) same.symm
      simpa only [LaminarTunnels, BelowTunnel, InsideTunnel, coordinateInterval, wallInterval,
        cmp, rev, Fin.lt_def] using laminar ne same
    · cases iBlock : upper i <;> cases jBlock : upper j <;> simp [iBlock, jBlock] at same
      · exact Or.inl (wallCoordinate_lt_across upper rank iBlock jBlock)
      · exact Or.inr (Or.inl (wallCoordinate_lt_across upper rank jBlock iBlock))

end WallLinks

end StackAssembly

end MapFolding
