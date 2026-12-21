import MapFolding.RayReflection
import MapFolding.TurnSubdivision
import MapFolding.TunnelInsertion

/-! Shortcut three consecutive alternating ray junctions in a wall order
when the layer interval occupied by the two middle tunnels is clear of
retained walls. -/

namespace MapFolding.AlternatingRayContraction

open StackAssembly TunnelWallOrder TurnSubdivision

/-- No wall lies strictly between the two walls of this tunnel. -/
def TunnelHasEmptyInterior {m : Nat} {first : Bool} {w : Fin m → Junction}
    (layout : TunnelWallOrder first w) (i : Fin (m + 1)) : Prop :=
  ∀ p : Wall m, ¬ BetweenWalls (layout.wallRank (false, i)).val
    (layout.wallRank (true, i)).val (layout.wallRank p).val

variable {n : Nat}

/-- The word after replacing the three cuts by one copy of the first cut. -/
def contract (word : Fin (n + 2) → Junction) (pivot : Fin n) : Fin n → Junction :=
  word ∘ keepCut pivot

/-- A block of the form north–south–north or south–north–south. -/
structure IsAlternating (word : Fin (n + 2) → Junction) (pivot : Fin n) : Prop where
  ray : (word (blockCut pivot 0)).switchWalls = true
  middle : word (blockCut pivot 1) = (word (blockCut pivot 0)).reflectRows
  last : word (blockCut pivot 2) = word (blockCut pivot 0)

variable {word : Fin (n + 2) → Junction} {first : Bool}

theorem IsAlternating.switch {pivot : Fin n} (h : IsAlternating word pivot) (i : Fin 3) :
    (word (blockCut pivot i)).switchWalls = true := by
  fin_cases i
  · exact h.ray
  · change (word (blockCut pivot 1)).switchWalls = true
    rw [h.middle, Junction.switchWalls_reflectRows]
    exact h.ray
  · change (word (blockCut pivot 2)).switchWalls = true
    rw [h.last]
    exact h.ray

theorem keep_pivot (pivot : Fin n) : keepCut pivot pivot = blockCut pivot 0 := by
  apply Fin.ext
  change (if pivot.val ≤ pivot.val then pivot.val else pivot.val + 2) = pivot.val + 0
  simp

theorem phase_block {pivot : Fin n} (h : IsAlternating word pivot) (j : Fin 3) :
    tunnelPhase first word (blockColumn pivot ⟨j.val + 1, by omega⟩) =
      !(tunnelPhase first word (blockColumn pivot ⟨j.val, by omega⟩)) := by
  rw [← block_right, tunnelPhase_succ, block_left, h.switch j, Bool.xor_true]

/-- Contraction preserves the wall orientation of every retained column. -/
theorem tunnelPhase_keep {pivot : Fin n} (h : IsAlternating word pivot) (i : Fin (n + 1)) :
    tunnelPhase first word (keepColumn pivot i) =
      tunnelPhase first (contract word pivot) i := by
  induction i using Fin.induction with
  | zero =>
    have zero : keepColumn pivot 0 = 0 := Fin.ext (by simp [keepColumn])
    rw [zero, tunnelPhase_zero, tunnelPhase_zero]
  | succ j ih =>
    rw [tunnelPhase_succ]
    by_cases same : j = pivot
    · subst j
      have p₀ := phase_block (first := first) h 0
      have p₁ := phase_block (first := first) h 1
      have p₂ := phase_block (first := first) h 2
      change tunnelPhase first word (blockColumn pivot 1) =
        !tunnelPhase first word (blockColumn pivot 0) at p₀
      change tunnelPhase first word (blockColumn pivot 2) =
        !tunnelPhase first word (blockColumn pivot 1) at p₁
      change tunnelPhase first word (blockColumn pivot 3) =
        !tunnelPhase first word (blockColumn pivot 2) at p₂
      rw [(pivot_columns pivot).2, p₂, p₁, p₀, Bool.not_not,
        ← (pivot_columns pivot).1, ih, contract, Function.comp_apply, keep_pivot, h.ray,
        Bool.xor_true]
    · rw [keep_right pivot j same, tunnelPhase_succ, ← keep_left, ih]
      rfl

section Layout

variable (layout : TunnelWallOrder first word) (pivot : Fin n)

/-- The original layer rank of a retained wall. -/
def retainedRank (p : Wall n) : Nat :=
  (layout.wallRank (p.1, keepColumn pivot p.2)).val

/-- The layer rank of a wall in the four-column block. -/
def blockRank (i : Fin 4) (side : Bool) : Nat :=
  (layout.wallRank (side, blockColumn pivot i)).val

/-- The interval spanning the two deleted tunnels contains no retained wall. -/
def BandClear : Prop :=
  ∀ p : Wall n,
    retainedRank layout pivot p < min (blockRank layout pivot 1 false) (blockRank layout pivot 2 false) ∨
      max (blockRank layout pivot 1 true) (blockRank layout pivot 2 true) < retainedRank layout pivot p

private def interval (i : Fin 4) : Nat × Nat :=
  wallInterval layout.wallRank (blockColumn pivot i)

private theorem ordered_block (i : Fin 4) : blockRank layout pivot i false < blockRank layout pivot i true :=
  layout.ordered _

private theorem block_step (i : Fin 3) :
    TunnelStep (word (blockCut pivot i))
      (tunnelPhase first word (blockColumn pivot ⟨i.val, by omega⟩))
      (interval layout pivot ⟨i.val, by omega⟩) (interval layout pivot ⟨i.val + 1, by omega⟩) := by
  simpa only [block_left, block_right, interval] using layout.step (blockCut pivot i)

private theorem chain (h : IsAlternating word pivot) :
    (BelowTunnel (interval layout pivot 0) (interval layout pivot 1) ∧
      BelowTunnel (interval layout pivot 1) (interval layout pivot 2) ∧
      BelowTunnel (interval layout pivot 2) (interval layout pivot 3)) ∨
    (BelowTunnel (interval layout pivot 1) (interval layout pivot 0) ∧
      BelowTunnel (interval layout pivot 2) (interval layout pivot 1) ∧
      BelowTunnel (interval layout pivot 3) (interval layout pivot 2)) := by
  have left := block_step layout pivot 0
  have middle := block_step layout pivot 1
  have right := block_step layout pivot 2
  have p₀ := phase_block (first := first) h 0
  have p₁ := phase_block (first := first) h 1
  change tunnelPhase first word (blockColumn pivot 1) =
    !tunnelPhase first word (blockColumn pivot 0) at p₀
  change tunnelPhase first word (blockColumn pivot 2) =
    !tunnelPhase first word (blockColumn pivot 1) at p₁
  change TunnelStep _ (tunnelPhase first word (blockColumn pivot 1))
    (interval layout pivot 1) (interval layout pivot 2) at middle
  change TunnelStep _ (tunnelPhase first word (blockColumn pivot 2))
    (interval layout pivot 2) (interval layout pivot 3) at right
  change TunnelStep _ (tunnelPhase first word (blockColumn pivot 0))
    (interval layout pivot 0) (interval layout pivot 1) at left
  rw [p₀, h.middle] at middle
  rw [p₁, p₀, h.last, Bool.not_not] at right
  have ray := h.ray
  cases letter : word (blockCut pivot 0) <;> cases p : tunnelPhase first word (blockColumn pivot 0) <;>
    simp_all [Junction.switchWalls, Junction.reflectRows, TunnelStep]

private theorem coord_injective : Function.Injective (retainedRank layout pivot) := by
  intro a b eq
  have same := layout.distinct (Fin.ext eq)
  exact Prod.ext (congrArg (fun wall : Wall (n + 2) => wall.1) same) (keep_injective pivot (congrArg Prod.snd same))

private theorem coordinate_interval (i : Fin (n + 1)) :
    coordinateInterval (retainedRank layout pivot) i = wallInterval layout.wallRank (keepColumn pivot i) := rfl

private theorem step (h : IsAlternating word pivot) (j : Fin n) :
    TunnelStep (contract word pivot j) (tunnelPhase first (contract word pivot) j.castSucc)
      (coordinateInterval (retainedRank layout pivot) j.castSucc)
      (coordinateInterval (retainedRank layout pivot) j.succ) := by
  rw [← tunnelPhase_keep h, coordinate_interval, coordinate_interval]
  by_cases same : j = pivot
  · subst j
    rw [contract, Function.comp_apply, keep_pivot, (pivot_columns pivot).1, (pivot_columns pivot).2]
    change TunnelStep _ _ (interval layout pivot 0) (interval layout pivot 3)
    have left := block_step layout pivot 0
    change TunnelStep _ (tunnelPhase first word (blockColumn pivot 0))
      (interval layout pivot 0) (interval layout pivot 1) at left
    have levels := chain layout pivot h
    have o₀ := ordered_block layout pivot 0
    have o₁ := ordered_block layout pivot 1
    have o₂ := ordered_block layout pivot 2
    have ray := h.ray
    cases letter : word (blockCut pivot 0) <;> cases p : tunnelPhase first word (blockColumn pivot 0) <;>
      simp_all [Junction.switchWalls, TunnelStep, BelowTunnel, interval, wallInterval, blockRank] <;> omega
  · rw [keep_left, keep_right pivot j same]
    exact layout.step (keepCut pivot j)

private theorem retained_link (j : Fin n) (ne : j ≠ pivot) (side : Bool) :
    let old := link word (keepCut pivot j) side
    let new := link (contract word pivot) j side
    (layout.wallRank old.1).val = retainedRank layout pivot new.1 ∧
      (layout.wallRank old.2).val = retainedRank layout pivot new.2 := by
  simp only [link, retainedRank, contract, Function.comp_apply, keep_left, keep_right pivot j ne, eq_self, and_self]

private theorem shortcut_link (h : IsAlternating word pivot) (side : Bool) :
    let new := link (contract word pivot) pivot side
    retainedRank layout pivot new.1 = blockRank layout pivot 0 side ∧
      retainedRank layout pivot new.2 = blockRank layout pivot 3 (!side) := by
  simp only [link, retainedRank, contract, Function.comp_apply, keep_pivot, h.ray, Bool.xor_true, blockRank,
    (pivot_columns pivot).1, (pivot_columns pivot).2, eq_self, and_self]

private theorem old_block_link (h : IsAlternating word pivot) (i : Fin 3) (side : Bool) :
    let old := link word (blockCut pivot i) side
    (layout.wallRank old.1).val = blockRank layout pivot ⟨i.val, by omega⟩ side ∧
      (layout.wallRank old.2).val = blockRank layout pivot ⟨i.val + 1, by omega⟩ (!side) := by
  simp only [link, blockRank, block_left, block_right, h.switch, Bool.xor_true, eq_self, and_self]

private theorem between_join_iff {a b c d x : Nat}
    (chain : (a < b ∧ b < c ∧ c < d) ∨ (d < c ∧ c < b ∧ b < a))
    (outside : (x < b ∧ x < c) ∨ (b < x ∧ c < x)) :
    BetweenWalls a d x ↔ BetweenWalls a b x ∨ BetweenWalls c d x := by
  unfold BetweenWalls
  omega

private theorem shortcut_between (h : IsAlternating word pivot) (clear : BandClear layout pivot)
    (side : Bool) (p : Wall n) :
    let a := blockRank layout pivot 0 side
    let b := blockRank layout pivot 1 (!side)
    let c := blockRank layout pivot 2 side
    let d := blockRank layout pivot 3 (!side)
    BetweenWalls a d (retainedRank layout pivot p) ↔
      BetweenWalls a b (retainedRank layout pivot p) ∨ BetweenWalls c d (retainedRank layout pivot p) := by
  have levels := chain layout pivot h
  simp only [BelowTunnel, interval, wallInterval] at levels
  change (blockRank layout pivot 0 true < blockRank layout pivot 1 false ∧
      blockRank layout pivot 1 true < blockRank layout pivot 2 false ∧
      blockRank layout pivot 2 true < blockRank layout pivot 3 false) ∨
    (blockRank layout pivot 1 true < blockRank layout pivot 0 false ∧
      blockRank layout pivot 2 true < blockRank layout pivot 1 false ∧
      blockRank layout pivot 3 true < blockRank layout pivot 2 false) at levels
  have o₀ := ordered_block layout pivot 0
  have o₁ := ordered_block layout pivot 1
  have o₂ := ordered_block layout pivot 2
  have o₃ := ordered_block layout pivot 3
  have outside := clear p
  cases side <;> apply between_join_iff <;> simp only [Bool.not_true, Bool.not_false] <;> omega

private theorem nonalternating {a b x y : Nat}
    (same : BetweenWalls a b x ↔ BetweenWalls a b y) : ¬ Alternates a b x y := by
  unfold Alternates BetweenWalls at *
  omega

private theorem shortcut_noncrossing (h : IsAlternating word pivot) (clear : BandClear layout pivot)
    (j : Fin n) (ne : j ≠ pivot) (parity : pivot.val % 2 = j.val % 2) (side other : Bool) :
    ¬ linkCrosses (retainedRank layout pivot)
      (link (contract word pivot) pivot side) (link (contract word pivot) j other) := by
  let endpoint := link (contract word pivot) j other
  have ends := retained_link layout pivot j ne other
  have shortcut := shortcut_link layout pivot h side
  have old (i : Fin 3) (even : i.val % 2 = 0) :
      BetweenWalls (blockRank layout pivot ⟨i.val, by omega⟩ side)
        (blockRank layout pivot ⟨i.val + 1, by omega⟩ (!side)) (retainedRank layout pivot endpoint.1) ↔
      BetweenWalls (blockRank layout pivot ⟨i.val, by omega⟩ side)
        (blockRank layout pivot ⟨i.val + 1, by omega⟩ (!side)) (retainedRank layout pivot endpoint.2) := by
    have different : blockCut pivot i ≠ keepCut pivot j := by
      intro eq
      have val : pivot.val + i.val = (keepCut pivot j).val := congrArg Fin.val eq
      have separated := keep_cut_separated pivot j ne
      omega
    have sameSide : (blockCut pivot i).val % 2 = (keepCut pivot j).val % 2 := by
      rw [keep_parity]
      change (pivot.val + i.val) % 2 = j.val % 2
      omega
    have oldEnds := old_block_link layout pivot h i side
    have between := layout.link_between_iff different sameSide side other
    change BetweenWalls (layout.wallRank (link word (blockCut pivot i) side).1).val
        (layout.wallRank (link word (blockCut pivot i) side).2).val
        (layout.wallRank (link word (keepCut pivot j) other).1).val ↔
      BetweenWalls (layout.wallRank (link word (blockCut pivot i) side).1).val
        (layout.wallRank (link word (blockCut pivot i) side).2).val
        (layout.wallRank (link word (keepCut pivot j) other).2).val at between
    rw [oldEnds.1, oldEnds.2, ends.1, ends.2] at between
    exact between
  have x := shortcut_between layout pivot h clear side endpoint.1
  have y := shortcut_between layout pivot h clear side endpoint.2
  dsimp only at x y
  change ¬ Alternates _ _ (retainedRank layout pivot endpoint.1) (retainedRank layout pivot endpoint.2)
  rw [shortcut.1, shortcut.2]
  apply nonalternating
  rw [x, y]
  exact or_congr (old 0 rfl) (old 2 rfl)

private theorem links (h : IsAlternating word pivot) (clear : BandClear layout pivot)
    (j k : Fin n) (ne : j ≠ k) (parity : j.val % 2 = k.val % 2) (a b : Bool) :
    ¬ linkCrosses (retainedRank layout pivot) (link (contract word pivot) j a) (link (contract word pivot) k b) := by
  by_cases hj : j = pivot
  · subst j
    exact shortcut_noncrossing layout pivot h clear k (Ne.symm ne) parity a b
  by_cases hk : k = pivot
  · subst k
    intro cross
    apply shortcut_noncrossing layout pivot h clear j ne parity.symm b a
    unfold linkCrosses Alternates at *
    exact cross.symm
  have old := layout.links (keepCut pivot j) (keepCut pivot k) (fun eq => ne (keep_cut_injective pivot eq))
    ((keep_parity pivot j).trans (parity.trans (keep_parity pivot k).symm)) a b
  have ja := retained_link layout pivot j hj a
  have kb := retained_link layout pivot k hk b
  unfold linkCrosses
  rw [← ja.1, ← ja.2, ← kb.1, ← kb.2]
  exact old


/-- Every alternating three-ray block with a clear band can be replaced by
its first ray. The retained wall ranks keep their relative order. -/
theorem exists_wall_order_contract (h : IsAlternating word pivot) (clear : BandClear layout pivot) :
    ∃ short : TunnelWallOrder first (contract word pivot), ∀ a b,
      short.wallRank a < short.wallRank b ↔ retainedRank layout pivot a < retainedRank layout pivot b :=
  exists_wall_order_of_coordinates (retainedRank layout pivot) (coord_injective layout pivot)
    (fun i => layout.ordered (keepColumn pivot i))
    (fun ne => layout.laminar (fun eq => ne (keep_injective pivot eq)))
    (step layout pivot h) (links layout pivot h clear)

/-- Contracting a clear alternating band preserves exposure of both
terminal walls. The shortcut joins the intervals of the two outer
links on the same folded side. -/
theorem exists_wall_order_contract_with_terminal_page (h : IsAlternating word pivot)
    (clear : BandClear layout pivot) (free : layout.TerminalPageExposed) :
    ∃ short : TunnelWallOrder first (contract word pivot), short.TerminalPageExposed := by
  obtain ⟨short,cmp⟩ := exists_wall_order_contract layout pivot h clear
  have last : keepColumn pivot (Fin.last n) = Fin.last (n+2) := by
    apply Fin.ext
    have bound := pivot.isLt
    simp [keepColumn,show ¬ n ≤ pivot.val by omega]
  refine ⟨short,fun j page a b => ?_⟩
  let point : Wall n := (a,Fin.last n)
  suffices outside : ¬ BetweenWalls
      (retainedRank layout pivot (link (contract word pivot) j b).1)
      (retainedRank layout pivot (link (contract word pivot) j b).2)
      (retainedRank layout pivot point) by
    simpa only [BetweenWalls,← Fin.lt_def,cmp,point] using outside
  by_cases same : j = pivot
  · subst j
    have avoids (i : Fin 3) (even : i.val % 2 = 0) :
        ¬ BetweenWalls (blockRank layout pivot ⟨i.val,by omega⟩ b)
          (blockRank layout pivot ⟨i.val+1,by omega⟩ (!b)) (retainedRank layout pivot point) := by
      have side : (blockCut pivot i).val % 2 = (n+2) % 2 := by
        change (pivot.val + i.val) % 2 = (n+2) % 2
        omega
      have original := free (blockCut pivot i) side a b
      obtain ⟨lo,hi⟩ := old_block_link layout pivot h i b
      simpa only [← lo,← hi,retainedRank,point,last] using original
    obtain ⟨lo,hi⟩ := shortcut_link layout pivot h b
    have bridge := shortcut_between layout pivot h clear b point
    dsimp only at bridge
    rw [lo,hi,bridge]
    exact fun hit => hit.elim (avoids 0 rfl) (avoids 2 rfl)
  · have oldPage : (keepCut pivot j).val % 2 = (n+2) % 2 := by
      rw [keep_parity]
      omega
    obtain ⟨lo,hi⟩ := retained_link layout pivot j same b
    rw [← lo,← hi]
    simpa only [retainedRank,point,last] using free (keepCut pivot j) oldPage a b

end Layout

/-- A stack with a clear alternating-ray band certifies foldability of
the contracted word. -/
theorem flatFoldable_contract {pivot : Fin n} (layout : TunnelWallOrder first word) (h : IsAlternating word pivot)
    (clear : BandClear layout pivot) :
    FlatFoldable (Assignment.fromJunctions first (contract word pivot)) := by
  obtain ⟨short, _⟩ := exists_wall_order_contract layout pivot h clear
  exact (flatFoldable_iff_tunnelWallOrder first _).mpr ⟨short⟩

end MapFolding.AlternatingRayContraction
