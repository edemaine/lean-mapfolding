import MapFolding.AlternatingRayContraction
import MapFolding.WordIntervalOrders

/-! Insert two tunnels beside the first tunnel of a ray cut. Spacing the
old ranks leaves four free ranks next to the wall facing the other
tunnel. If the first tunnel contains no other wall, the first two new
cuts can avoid all retained walls and the third inherits the old check. -/

namespace MapFolding.AlternatingRayContraction

open StackAssembly TunnelWallOrder TurnSubdivision

variable {n : Nat} {first : Bool} {word : Fin (n + 2) → Junction} {pivot : Fin n}

/-- No other wall lies strictly between the walls of the first tunnel
of the shortcut. -/
def FirstTunnelEmpty (layout : TunnelWallOrder first (contract word pivot)) : Prop :=
  TunnelHasEmptyInterior layout pivot.castSucc

private def insertedColumn (pivot : Fin n) (second : Bool) : Fin (n + 3) :=
  blockColumn pivot (if second then 2 else 1)

private def oldColumn (pivot : Fin n) (j : Fin (n + 3)) : Fin (n + 1) :=
  ⟨if j.val ≤ pivot.val then j.val else j.val - 2, by split_ifs <;> omega⟩

private theorem old_keep (pivot : Fin n) (j : Fin (n + 1)) : oldColumn pivot (keepColumn pivot j) = j := by
  apply Fin.ext
  by_cases before : j.val ≤ pivot.val
  · simp [oldColumn, keepColumn, before]
  · have after : ¬ j.val + 2 ≤ pivot.val := by omega
    simp [oldColumn, keepColumn, before, after]

private theorem column_cases (pivot : Fin n) (j : Fin (n + 3)) :
    (∃ k, keepColumn pivot k = j) ∨ (∃ second, insertedColumn pivot second = j) := by
  by_cases before : j.val ≤ pivot.val
  · exact Or.inl ⟨⟨j.val, by omega⟩, Fin.ext (by simpa [keepColumn] using before)⟩
  by_cases after : pivot.val + 2 < j.val
  · refine Or.inl ⟨⟨j.val - 2, by omega⟩, Fin.ext ?_⟩
    have left : ¬ j.val - 2 ≤ pivot.val := by omega
    simp [keepColumn, left, show 2 ≤ j.val by omega]
  · have inner : j.val = pivot.val + 1 ∨ j.val = pivot.val + 2 := by omega
    exact Or.inr (inner.elim (fun eq => ⟨false, Fin.ext eq.symm⟩) (fun eq => ⟨true, Fin.ext eq.symm⟩))

private theorem cut_cases (pivot : Fin n) (j : Fin (n + 2)) :
    (∃ k, k ≠ pivot ∧ keepCut pivot k = j) ∨ (∃ i, blockCut pivot i = j) := by
  by_cases before : j.val < pivot.val
  · refine Or.inl ⟨⟨j.val, by omega⟩, ?_, Fin.ext ?_⟩
    · intro eq
      have same := congrArg Fin.val eq
      exact (Nat.ne_of_lt before) same
    · simpa [keepCut] using Nat.le_of_lt before
  by_cases after : pivot.val + 2 < j.val
  · refine Or.inl ⟨⟨j.val - 2, by omega⟩, ?_, Fin.ext ?_⟩
    · intro eq
      have same : j.val - 2 = pivot.val := congrArg Fin.val eq
      omega
    · have left : ¬ j.val - 2 ≤ pivot.val := by omega
      simp [keepCut, left, show 2 ≤ j.val by omega]
  · refine Or.inr ⟨⟨j.val - pivot.val, by omega⟩, Fin.ext ?_⟩
    simp [blockCut, show pivot.val ≤ j.val by omega]

section Expansion

variable (layout : TunnelWallOrder first (contract word pivot))

private def rank (p : Wall n) : Nat := (layout.wallRank p).val

private def ascending : Bool :=
  (contract word pivot pivot == .north) ^^ tunnelPhase first (contract word pivot) pivot.castSucc

private def wide (p : Wall n) : Nat := 5 * rank layout p + 4

private theorem wide_lt (a b : Wall n) : wide layout a < wide layout b ↔ rank layout a < rank layout b := by
  unfold wide
  omega

private theorem wide_injective : Function.Injective (wide layout) := by
  intro a b eq
  apply layout.distinct
  apply Fin.ext
  change rank layout a = rank layout b
  unfold wide at eq
  omega

private def anchor : Nat := 5 * rank layout (ascending (first := first) (word := word) (pivot := pivot), pivot.castSucc)

private def insertedRank (second side : Bool) : Nat :=
  anchor layout + (if ascending (first := first) (word := word) (pivot := pivot)
    then 5 + 2 * second.toNat else 2 * (!second).toNat) + side.toNat

private def coord (p : Wall (n + 2)) : Nat :=
  if p.2 = insertedColumn pivot false then insertedRank layout false p.1
  else if p.2 = insertedColumn pivot true then insertedRank layout true p.1
  else wide layout (p.1, oldColumn pivot p.2)

private theorem coord_keep (side : Bool) (j : Fin (n + 1)) :
    coord layout (side, keepColumn pivot j) = wide layout (side, j) := by
  obtain ⟨one, two⟩ := keep_away_from_removed pivot j
  simp [coord, insertedColumn, one, two, old_keep]

private theorem coord_inserted (second side : Bool) :
    coord layout (side, insertedColumn pivot second) = insertedRank layout second side := by
  have ne : insertedColumn pivot true ≠ insertedColumn pivot false := by
    intro eq
    have val : pivot.val + 2 = pivot.val + 1 := congrArg Fin.val eq
    omega
  cases second <;> simp [coord, ne]

private theorem inserted_outside (p : Wall n) :
    if ascending (first := first) (word := word) (pivot := pivot) then
      wide layout p < anchor layout + 5 ∨ anchor layout + 8 < wide layout p
    else wide layout p < anchor layout ∨ anchor layout + 3 < wide layout p := by
  unfold wide anchor
  split <;> omega

private theorem coord_injective : Function.Injective (coord layout) := by
  intro ⟨a, i⟩ ⟨b, j⟩ eq
  rcases column_cases pivot i with ⟨k, rfl⟩ | ⟨s, rfl⟩ <;>
    rcases column_cases pivot j with ⟨l, rfl⟩ | ⟨t, rfl⟩
  · simp only [coord_keep] at eq
    cases wide_injective layout eq
    rfl
  · simp only [coord_keep, coord_inserted] at eq
    have outside := inserted_outside layout (a,k)
    cases h : ascending (first := first) (word := word) (pivot := pivot) <;> cases b <;> cases t <;>
      simp only [insertedRank, h, Bool.false_eq_true, ↓reduceIte, Bool.not_true, Bool.not_false,
        Bool.toNat_false, Bool.toNat_true] at outside eq <;> omega
  · simp only [coord_keep, coord_inserted] at eq
    have outside := inserted_outside layout (b,l)
    cases h : ascending (first := first) (word := word) (pivot := pivot) <;> cases a <;> cases s <;>
      simp only [insertedRank, h, Bool.false_eq_true, ↓reduceIte, Bool.not_true, Bool.not_false,
        Bool.toNat_false, Bool.toNat_true] at outside eq <;> omega
  · simp only [coord_inserted, insertedRank] at eq
    cases h : ascending (first := first) (word := word) (pivot := pivot) <;>
      cases s <;> cases t <;> cases a <;> cases b <;>
      simp only [h, Bool.false_eq_true, ↓reduceIte, Bool.not_true, Bool.not_false,
        Bool.toNat_false, Bool.toNat_true] at eq <;> first | rfl | omega

private theorem old_direction (h : IsAlternating word pivot) :
    if ascending (first := first) (word := word) (pivot := pivot) then
      rank layout (true, pivot.castSucc) < rank layout (false, pivot.succ)
    else rank layout (true, pivot.succ) < rank layout (false, pivot.castSucc) := by
  have ray : (contract word pivot pivot).switchWalls = true := by
    simpa only [contract, Function.comp_apply, keep_pivot] using h.ray
  have move := layout.step pivot
  cases letter : contract word pivot pivot <;>
    cases phase : tunnelPhase first (contract word pivot) pivot.castSucc <;>
    simp_all [ascending, Junction.switchWalls, TunnelStep, BelowTunnel, wallInterval, rank]

private theorem block_space (h : IsAlternating word pivot) :
    if ascending (first := first) (word := word) (pivot := pivot) then
      wide layout (true, pivot.castSucc) < insertedRank layout false false ∧
      insertedRank layout false true < insertedRank layout true false ∧
      insertedRank layout true true < wide layout (false, pivot.succ)
    else
      wide layout (true, pivot.succ) < insertedRank layout true false ∧
      insertedRank layout true true < insertedRank layout false false ∧
      insertedRank layout false true < wide layout (false, pivot.castSucc) := by
  have old := old_direction layout h
  cases heading : ascending (first := first) (word := word) (pivot := pivot) <;>
    simp only [wide, insertedRank, anchor, heading, Bool.false_eq_true, ↓reduceIte,
      Bool.not_false, Bool.not_true, Bool.toNat_false, Bool.toNat_true] at old ⊢ <;> omega

private theorem block_ranks (side : Bool) :
    coord layout (side, blockColumn pivot 0) = wide layout (side, pivot.castSucc) ∧
    coord layout (side, blockColumn pivot 1) = insertedRank layout false side ∧
    coord layout (side, blockColumn pivot 2) = insertedRank layout true side ∧
    coord layout (side, blockColumn pivot 3) = wide layout (side, pivot.succ) :=
  ⟨by rw [← (pivot_columns pivot).1, coord_keep],
    coord_inserted layout false side, coord_inserted layout true side,
    by rw [← (pivot_columns pivot).2, coord_keep]⟩

private theorem block_direction (h : IsAlternating word pivot) (i : Fin 3) :
    ((word (blockCut pivot i) == .north) ^^ tunnelPhase first word (blockCut pivot i).castSucc) =
      ascending (first := first) (word := word) (pivot := pivot) := by
  have phase := tunnelPhase_keep (first := first) h pivot.castSucc
  rw [(pivot_columns pivot).1] at phase
  have p₀ := phase_block (first := first) h 0
  have p₁ := phase_block (first := first) h 1
  change tunnelPhase first word (blockColumn pivot 1) = !tunnelPhase first word (blockColumn pivot 0) at p₀
  change tunnelPhase first word (blockColumn pivot 2) = !tunnelPhase first word (blockColumn pivot 1) at p₁
  unfold ascending
  rw [← phase, contract, Function.comp_apply, keep_pivot]
  fin_cases i
  · rfl
  · change ((word (blockCut pivot 1) == .north) ^^ tunnelPhase first word (blockColumn pivot 1)) = _
    rw [h.middle, p₀]
    have ray := h.ray
    cases letter : word (blockCut pivot 0) <;> cases p : tunnelPhase first word (blockColumn pivot 0) <;>
      simp_all [Junction.reflectRows, Junction.switchWalls]
  · change ((word (blockCut pivot 2) == .north) ^^ tunnelPhase first word (blockColumn pivot 2)) = _
    rw [h.last, p₁, p₀, Bool.not_not]

private theorem step_of_direction {letter : Junction} {phase : Bool} {a b : Nat × Nat}
    (ray : letter.switchWalls = true)
    (move : if ((letter == .north) ^^ phase) then BelowTunnel a b else BelowTunnel b a) :
    TunnelStep letter phase a b := by
  cases letter <;> cases phase <;> simp_all [Junction.switchWalls, TunnelStep]

private theorem block_step (h : IsAlternating word pivot) (i : Fin 3) :
    TunnelStep (word (blockCut pivot i)) (tunnelPhase first word (blockCut pivot i).castSucc)
      (coordinateInterval (coord layout) (blockCut pivot i).castSucc)
      (coordinateInterval (coord layout) (blockCut pivot i).succ) := by
  apply step_of_direction (h.switch i)
  rw [block_direction h, block_left, block_right]
  have ranks0 := block_ranks layout false
  have ranks1 := block_ranks layout true
  have moves := block_space layout h
  fin_cases i
  · change (if ascending then coord layout (true, blockColumn pivot 0) < coord layout (false, blockColumn pivot 1)
      else coord layout (true, blockColumn pivot 1) < coord layout (false, blockColumn pivot 0))
    rw [ranks1.1, ranks0.2.1, ranks1.2.1, ranks0.1]
    cases heading : ascending (first := first) (word := word) (pivot := pivot) <;> simp [heading] at moves ⊢
    · exact moves.2.2
    · exact moves.1
  · change (if ascending then coord layout (true, blockColumn pivot 1) < coord layout (false, blockColumn pivot 2)
      else coord layout (true, blockColumn pivot 2) < coord layout (false, blockColumn pivot 1))
    rw [ranks1.2.1, ranks0.2.2.1, ranks1.2.2.1, ranks0.2.1]
    cases heading : ascending (first := first) (word := word) (pivot := pivot) <;> simp [heading] at moves ⊢ <;>
      exact moves.2.1
  · change (if ascending then coord layout (true, blockColumn pivot 2) < coord layout (false, blockColumn pivot 3)
      else coord layout (true, blockColumn pivot 3) < coord layout (false, blockColumn pivot 2))
    rw [ranks1.2.2.1, ranks0.2.2.2, ranks1.2.2.2, ranks0.2.2.1]
    cases heading : ascending (first := first) (word := word) (pivot := pivot) <;> simp [heading] at moves ⊢
    · exact moves.1
    · exact moves.2.2

private theorem below_keep (i j : Fin (n + 1)) :
    BelowTunnel (coordinateInterval (coord layout) (keepColumn pivot i))
      (coordinateInterval (coord layout) (keepColumn pivot j)) ↔
    BelowTunnel (wallInterval layout.wallRank i) (wallInterval layout.wallRank j) := by
  simp only [BelowTunnel, coordinateInterval, wallInterval, coord_keep, wide_lt, rank]

private theorem inside_keep (i j : Fin (n + 1)) :
    InsideTunnel (coordinateInterval (coord layout) (keepColumn pivot i))
      (coordinateInterval (coord layout) (keepColumn pivot j)) ↔
    InsideTunnel (wallInterval layout.wallRank i) (wallInterval layout.wallRank j) := by
  simp only [InsideTunnel, coordinateInterval, wallInterval, coord_keep, wide_lt, rank]

private theorem step (h : IsAlternating word pivot) (j : Fin (n + 2)) :
    TunnelStep (word j) (tunnelPhase first word j.castSucc)
      (coordinateInterval (coord layout) j.castSucc) (coordinateInterval (coord layout) j.succ) := by
  rcases cut_cases pivot j with ⟨k, other, rfl⟩ | ⟨i, rfl⟩
  · rw [← keep_left, ← keep_right pivot k other, tunnelPhase_keep h]
    have old := layout.step k
    change TunnelStep (word (keepCut pivot k)) _ _ _ at old
    cases letter : word (keepCut pivot k) <;> cases phase : tunnelPhase first (contract word pivot) k.castSucc <;>
      simpa only [letter, phase, TunnelStep, below_keep, inside_keep] using old
  · exact block_step layout h i

private theorem coord_ordered (j : Fin (n + 3)) : coord layout (false, j) < coord layout (true, j) := by
  rcases column_cases pivot j with ⟨k, rfl⟩ | ⟨i, rfl⟩
  · simp only [coord_keep, wide_lt]
    exact layout.ordered k
  · simp [coord_inserted, insertedRank]

private theorem inserted_keep_laminar (i : Bool) (j : Fin (n + 1)) :
    LaminarTunnels (coordinateInterval (coord layout) (insertedColumn pivot i))
      (coordinateInterval (coord layout) (keepColumn pivot j)) := by
  have lower := inserted_outside layout (false, j)
  have upper := inserted_outside layout (true, j)
  have ordered : wide layout (false, j) < wide layout (true, j) :=
    (wide_lt layout _ _).mpr (layout.ordered j)
  cases heading : ascending (first := first) (word := word) (pivot := pivot) <;> cases i <;>
    simp only [LaminarTunnels, BelowTunnel, InsideTunnel, coordinateInterval, coord_inserted, coord_keep,
      insertedRank, heading, Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.not_true,
      Bool.toNat_false, Bool.toNat_true] at lower upper ⊢ <;> omega

private theorem laminar : ∀ {i j : Fin (n + 3)}, i ≠ j →
    LaminarTunnels (coordinateInterval (coord layout) i) (coordinateInterval (coord layout) j) := by
  intro i j ne
  rcases column_cases pivot i with ⟨k, rfl⟩ | ⟨s, rfl⟩ <;>
    rcases column_cases pivot j with ⟨l, rfl⟩ | ⟨t, rfl⟩
  · simpa only [LaminarTunnels, below_keep, inside_keep] using
      layout.laminar (i := k) (j := l) (fun same => ne (congrArg (keepColumn pivot) same))
  · have other := inserted_keep_laminar layout t k
    unfold LaminarTunnels at other ⊢
    tauto
  · exact inserted_keep_laminar layout s l
  · cases s <;> cases t <;> try exact (ne rfl).elim
    all_goals
      cases heading : ascending (first := first) (word := word) (pivot := pivot) <;>
        simp only [LaminarTunnels, BelowTunnel, InsideTunnel, coordinateInterval, coord_inserted,
          insertedRank, heading, Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.not_true,
          Bool.toNat_false, Bool.toNat_true] <;> omega

private theorem kept_link (j : Fin n) (other : j ≠ pivot) (a : Bool) :
    let old := link (contract word pivot) j a
    let new := link word (keepCut pivot j) a
    coord layout new.1 = wide layout old.1 ∧ coord layout new.2 = wide layout old.2 := by
  simp only [link, contract, Function.comp_apply, ← keep_left, ← keep_right pivot j other, coord_keep,
    eq_self, and_self]

private theorem block_links (h : IsAlternating word pivot) (a : Bool) :
    let edge₀ := link word (blockCut pivot 0) a
    let edge₁ := link word (blockCut pivot 1) a
    let edge₂ := link word (blockCut pivot 2) a
    (coord layout edge₀.1 = wide layout (a, pivot.castSucc) ∧
      coord layout edge₀.2 = insertedRank layout false (!a)) ∧
    (coord layout edge₁.1 = insertedRank layout false a ∧ coord layout edge₁.2 = insertedRank layout true (!a)) ∧
    (coord layout edge₂.1 = insertedRank layout true a ∧
      coord layout edge₂.2 = wide layout (!a, pivot.succ)) := by
  simp only [link, h.switch, Bool.xor_true, block_left, block_right]
  change (coord layout (a, blockColumn pivot 0) = wide layout (a, pivot.castSucc) ∧
      coord layout (!a, blockColumn pivot 1) = insertedRank layout false (!a)) ∧
    (coord layout (a, blockColumn pivot 1) = insertedRank layout false a ∧
      coord layout (!a, blockColumn pivot 2) = insertedRank layout true (!a)) ∧
    (coord layout (a, blockColumn pivot 2) = insertedRank layout true a ∧
      coord layout (!a, blockColumn pivot 3) = wide layout (!a, pivot.succ))
  exact ⟨⟨(block_ranks layout a).1, (block_ranks layout (!a)).2.1⟩,
    ⟨(block_ranks layout a).2.1, (block_ranks layout (!a)).2.2.1⟩,
    ⟨(block_ranks layout a).2.2.1, (block_ranks layout (!a)).2.2.2⟩⟩

private theorem wide_between (a b p : Wall n) :
    BetweenWalls (wide layout a) (wide layout b) (wide layout p) ↔
      BetweenWalls (rank layout a) (rank layout b) (rank layout p) := by
  simp only [BetweenWalls, wide_lt]

private theorem outside_tunnel (clear : FirstTunnelEmpty layout) {p : Wall n}
    (different : p.2 ≠ pivot.castSucc) :
    wide layout p < wide layout (false, pivot.castSucc) ∨
      wide layout (true, pivot.castSucc) < wide layout p := by
  have notBetween := mt (wide_between layout _ _ p).mp (clear p)
  have ordered : wide layout (false, pivot.castSucc) < wide layout (true, pivot.castSucc) :=
    (wide_lt layout _ _).mpr (layout.ordered _)
  have ne (b : Bool) : wide layout p ≠ wide layout (b, pivot.castSucc) :=
    fun eq => different (congrArg Prod.snd (wide_injective layout eq))
  unfold BetweenWalls at notBetween
  have n₀ := ne false
  have n₁ := ne true
  omega

private theorem outside_inserted {p : Wall n}
    (outside : wide layout p < wide layout (false, pivot.castSucc) ∨
      wide layout (true, pivot.castSucc) < wide layout p) (i a : Bool) :
    (wide layout p < wide layout (false, pivot.castSucc) ∧ wide layout p < insertedRank layout i a) ∨
    (wide layout (true, pivot.castSucc) < wide layout p ∧ insertedRank layout i a < wide layout p) := by
  have left : rank layout (false, pivot.castSucc) < rank layout (true, pivot.castSucc) := layout.ordered _
  cases heading : ascending (first := first) (word := word) (pivot := pivot) <;> cases i <;> cases a <;>
    simp only [wide, insertedRank, anchor, heading, Bool.false_eq_true, ↓reduceIte,
      Bool.not_false, Bool.not_true, Bool.toNat_false, Bool.toNat_true] at outside ⊢ <;> omega

private theorem first_link_avoids (clear : FirstTunnelEmpty layout) (p : Wall n)
    (different : p.2 ≠ pivot.castSucc) (a : Bool) :
    ¬ BetweenWalls (wide layout (a, pivot.castSucc)) (insertedRank layout false (!a)) (wide layout p) := by
  have outside := outside_inserted layout (outside_tunnel layout clear different) false (!a)
  have ordered : wide layout (false, pivot.castSucc) < wide layout (true, pivot.castSucc) :=
    (wide_lt layout _ _).mpr (layout.ordered _)
  unfold BetweenWalls
  cases a <;> omega

private theorem middle_link_avoids (p : Wall n) (a : Bool) :
    ¬ BetweenWalls (insertedRank layout false a) (insertedRank layout true (!a)) (wide layout p) := by
  have outside := inserted_outside layout p
  unfold BetweenWalls
  cases heading : ascending (first := first) (word := word) (pivot := pivot) <;> cases a <;>
    simp only [insertedRank, heading, Bool.false_eq_true, ↓reduceIte,
      Bool.not_false, Bool.not_true, Bool.toNat_false, Bool.toNat_true] at outside ⊢ <;> omega

private theorem last_link_between (clear : FirstTunnelEmpty layout) (p : Wall n)
    (different : p.2 ≠ pivot.castSucc) (a : Bool) :
    BetweenWalls (insertedRank layout true a) (wide layout (!a, pivot.succ)) (wide layout p) ↔
      BetweenWalls (rank layout (a, pivot.castSucc)) (rank layout (!a, pivot.succ)) (rank layout p) := by
  rw [← wide_between layout]
  have outside := outside_inserted layout (outside_tunnel layout clear different) true a
  have ordered : wide layout (false, pivot.castSucc) < wide layout (true, pivot.castSucc) :=
    (wide_lt layout _ _).mpr (layout.ordered _)
  unfold BetweenWalls
  cases a <;> omega

private theorem nonalternating {a b x y : Nat}
    (same : BetweenWalls a b x ↔ BetweenWalls a b y) : ¬ Alternates a b x y := by
  unfold Alternates BetweenWalls at *
  omega

private theorem link_swap {f : Wall (n + 2) → Nat} {a b : Wall (n + 2) × Wall (n + 2)} :
    linkCrosses f a b ↔ linkCrosses f b a := by
  unfold linkCrosses Alternates
  exact or_comm

private theorem block_keep_noncrossing (h : IsAlternating word pivot) (clear : FirstTunnelEmpty layout)
    (i : Fin 3) (j : Fin n) (other : j ≠ pivot) (a b : Bool)
    (parity : (blockCut pivot i).val % 2 = (keepCut pivot j).val % 2) :
    ¬ linkCrosses (coord layout) (link word (blockCut pivot i) a) (link word (keepCut pivot j) b) := by
  let edge := link (contract word pivot) j b
  have both := kept_link layout j other b
  have block := block_links layout h a
  have sameSide (even : i.val % 2 = 0) : pivot.val % 2 = j.val % 2 := by
    rw [keep_parity] at parity
    change (pivot.val + i.val) % 2 = j.val % 2 at parity
    omega
  have ends (even : i.val % 2 = 0) : edge.1.2 ≠ pivot.castSucc ∧ edge.2.2 ≠ pivot.castSucc := by
    obtain ⟨x, y, _, _⟩ := separated_cuts (Ne.symm other) (sameSide even)
    exact ⟨Ne.symm x, Ne.symm y⟩
  unfold linkCrosses
  rw [both.1, both.2]
  change ¬ Alternates _ _ (wide layout edge.1) (wide layout edge.2)
  fin_cases i
  · change ¬ Alternates (coord layout (link word (blockCut pivot 0) a).1)
      (coord layout (link word (blockCut pivot 0) a).2) _ _
    rw [block.1.1, block.1.2]
    apply nonalternating
    exact iff_of_false (first_link_avoids layout clear edge.1 (ends rfl).1 a)
      (first_link_avoids layout clear edge.2 (ends rfl).2 a)
  · change ¬ Alternates (coord layout (link word (blockCut pivot 1) a).1)
      (coord layout (link word (blockCut pivot 1) a).2) _ _
    rw [block.2.1.1, block.2.1.2]
    exact nonalternating (iff_of_false (middle_link_avoids layout edge.1 a) (middle_link_avoids layout edge.2 a))
  · change ¬ Alternates (coord layout (link word (blockCut pivot 2) a).1)
      (coord layout (link word (blockCut pivot 2) a).2) _ _
    rw [block.2.2.1, block.2.2.2]
    apply nonalternating
    rw [last_link_between layout clear edge.1 (ends rfl).1 a,
      last_link_between layout clear edge.2 (ends rfl).2 a]
    have ray : (contract word pivot pivot).switchWalls = true := by
      simpa only [contract, Function.comp_apply, keep_pivot] using h.ray
    have old := layout.link_between_iff (Ne.symm other) (sameSide rfl) a b
    simpa only [rank, edge, link, ray, Bool.xor_true] using old

private theorem block_outer_noncrossing (h : IsAlternating word pivot) (a b : Bool) :
    ¬ linkCrosses (coord layout) (link word (blockCut pivot 0) a) (link word (blockCut pivot 2) b) := by
  have i := (block_links layout h a).1
  have j := (block_links layout h b).2.2
  unfold linkCrosses
  rw [i.1, i.2, j.1, j.2]
  have levels := block_space layout h
  have left : wide layout (false, pivot.castSucc) < wide layout (true, pivot.castSucc) :=
    (wide_lt layout _ _).mpr (layout.ordered _)
  have right : wide layout (false, pivot.succ) < wide layout (true, pivot.succ) :=
    (wide_lt layout _ _).mpr (layout.ordered _)
  cases heading : ascending (first := first) (word := word) (pivot := pivot) <;> cases a <;> cases b <;>
    simp only [insertedRank, heading, Bool.false_eq_true, ↓reduceIte, Bool.not_true, Bool.not_false,
      Bool.toNat_false, Bool.toNat_true] at levels ⊢ <;> unfold Alternates <;> omega

private theorem block_block_noncrossing (h : IsAlternating word pivot) (i j : Fin 3) (a b : Bool)
    (ne : blockCut pivot i ≠ blockCut pivot j)
    (parity : (blockCut pivot i).val % 2 = (blockCut pivot j).val % 2) :
    ¬ linkCrosses (coord layout) (link word (blockCut pivot i) a) (link word (blockCut pivot j) b) := by
  have ib := i.isLt
  have jb := j.isLt
  have distinct : i.val ≠ j.val := fun eq => ne (congrArg (blockCut pivot) (Fin.ext eq))
  change (pivot.val + i.val) % 2 = (pivot.val + j.val) % 2 at parity
  have casesIJ : (i.val = 0 ∧ j.val = 2) ∨ (i.val = 2 ∧ j.val = 0) := by omega
  rcases casesIJ with ⟨p, q⟩ | ⟨p, q⟩
  · have : i = 0 := Fin.ext p
    have : j = 2 := Fin.ext q
    subst i j
    exact block_outer_noncrossing layout h a b
  · have : i = 2 := Fin.ext p
    have : j = 0 := Fin.ext q
    subst i j
    exact fun cross => block_outer_noncrossing layout h b a (link_swap.mp cross)

private theorem links (h : IsAlternating word pivot) (clear : FirstTunnelEmpty layout)
    (j k : Fin (n + 2)) (ne : j ≠ k) (parity : j.val % 2 = k.val % 2) (a b : Bool) :
    ¬ linkCrosses (coord layout) (link word j a) (link word k b) := by
  rcases cut_cases pivot j with ⟨u, hu, rfl⟩ | ⟨i, rfl⟩ <;>
    rcases cut_cases pivot k with ⟨v, hv, rfl⟩ | ⟨l, rfl⟩
  · have ja := kept_link layout u hu a
    have kb := kept_link layout v hv b
    rw [keep_parity, keep_parity] at parity
    have old := layout.links u v (fun eq => ne (congrArg (keepCut pivot) eq)) parity a b
    unfold linkCrosses
    rw [ja.1, ja.2, kb.1, kb.2]
    exact fun crosses => old ((alternates_of_comparisons (wide_lt layout) _ _ _ _).mp crosses)
  · exact fun cross => block_keep_noncrossing layout h clear l u hu b a parity.symm (link_swap.mp cross)
  · exact block_keep_noncrossing layout h clear i v hv a b parity
  · exact block_block_noncrossing layout h i l a b ne parity

/-- An empty first tunnel at a shortcut admits the two extra tunnels
of the alternating block, while preserving all retained comparisons. -/
theorem exists_wall_order_expand (h : IsAlternating word pivot) (clear : FirstTunnelEmpty layout) :
    ∃ expanded : TunnelWallOrder first word, ∀ a b : Wall n,
      expanded.wallRank (a.1, keepColumn pivot a.2) < expanded.wallRank (b.1, keepColumn pivot b.2) ↔
        layout.wallRank a < layout.wallRank b := by
  obtain ⟨expanded, compare⟩ := exists_wall_order_of_coordinates _ (coord_injective layout)
    (coord_ordered layout) (laminar layout) (step layout h) (links layout h clear)
  refine ⟨expanded, fun a b => ?_⟩
  rw [compare, coord_keep, coord_keep, wide_lt]
  rfl

/-- Expanding an alternating block preserves exposure at any kept
column. At the shortcut's first tunnel, only the middle new link is
on the page tested by the split. -/
theorem exists_wall_order_expand_with_split (h : IsAlternating word pivot)
    (clear : FirstTunnelEmpty layout) {p : Fin (n+1)}
    (free : layout.SplitPageExposedAt p) :
    ∃ expanded : TunnelWallOrder first word, expanded.SplitPageExposedAt (keepColumn pivot p) := by
  obtain ⟨expanded,cmp⟩ := exists_wall_order_of_coordinates _ (coord_injective layout)
    (coord_ordered layout) (laminar layout) (step layout h) (links layout h clear)
  refine ⟨expanded, fun j side a b => ?_⟩
  let point : Wall n := (a,p)
  suffices outside : ¬ BetweenWalls (coord layout (link word j b).1)
      (coord layout (link word j b).2) (wide layout point) by
    simpa only [BetweenWalls,← Fin.lt_def,cmp,coord_keep,point] using outside
  rcases cut_cases pivot j with ⟨k,kept,rfl⟩ | ⟨i,rfl⟩
  · have oldSide : (k.val < p.val ∧ k.val % 2 = p.val % 2) ∨
        (p.val ≤ k.val ∧ k.val % 2 = (p.val+1) % 2) := by
      simp only [keepCut,keepColumn,Fin.val_mk] at side
      split_ifs at side <;> omega
    obtain ⟨begin,finish⟩ := kept_link layout k kept b
    rw [begin,finish]
    exact fun crossed => free k oldSide a b ((wide_between layout _ _ _).mp crossed)
  · have bridge := block_links layout h b
    have notFirst (offset : Fin 3) (even : offset.val % 2 = 0)
        (selected : ((blockCut pivot offset).val < (keepColumn pivot p).val ∧
            (blockCut pivot offset).val % 2 = (keepColumn pivot p).val % 2) ∨
          ((keepColumn pivot p).val ≤ (blockCut pivot offset).val ∧
            (blockCut pivot offset).val % 2 = ((keepColumn pivot p).val+1) % 2)) :
        p ≠ pivot.castSucc := by
      rintro rfl
      simp only [keepColumn,Fin.val_castSucc,le_refl,ite_true,blockCut,Fin.val_mk] at selected
      omega
    have offsets : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> decide
    rcases offsets with rfl | rfl | rfl
    · rw [bridge.1.1,bridge.1.2]
      exact first_link_avoids layout clear point (notFirst 0 rfl side) b
    · rw [bridge.2.1.1,bridge.2.1.2]
      exact middle_link_avoids layout point b
    · rw [bridge.2.2.1,bridge.2.2.2]
      have oldSide : (pivot.val < p.val ∧ pivot.val % 2 = p.val % 2) ∨
          (p.val ≤ pivot.val ∧ pivot.val % 2 = (p.val+1) % 2) := by
        change (pivot.val+2 < (keepColumn pivot p).val ∧
          (pivot.val+2) % 2 = (keepColumn pivot p).val % 2) ∨
          ((keepColumn pivot p).val ≤ pivot.val+2 ∧
            (pivot.val+2) % 2 = ((keepColumn pivot p).val+1) % 2) at side
        simp only [keepColumn,Fin.val_mk] at side
        split_ifs at side <;> omega
      intro crossed
      have old := (last_link_between layout clear point (notFirst 2 rfl side) b).mp crossed
      exact free pivot oldSide a b (by
        simpa only [link,h.switch,contract,Function.comp_apply,keep_pivot,Bool.xor_true,rank] using old)

end Expansion

/-- The original alternating block can be restored in a stack whose
shortcut has an empty first tunnel. -/
theorem flatFoldable_expand_of_empty_tunnel (layout : TunnelWallOrder first (contract word pivot))
    (h : IsAlternating word pivot) (clear : FirstTunnelEmpty layout) :
    FlatFoldable (Assignment.fromJunctions first word) := by
  obtain ⟨expanded, _⟩ := exists_wall_order_expand layout h clear
  exact (flatFoldable_iff_tunnelWallOrder first _).mpr ⟨expanded⟩

end MapFolding.AlternatingRayContraction
