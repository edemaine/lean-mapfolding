import MapFolding.PackedReturnShade
import MapFolding.PackedFanImprove

/-! Combine `PackedReturnShade` with `PackedFanImprove` for an arbitrary zone
partition `F : Zones s r`.

For any return visit between two consecutive zone crossings where the inner
crossing `i` is terminal and splits across the outer crossing `j` (in either
word order `j < i` or `i < j`):
1. The shade-defined block `ReturnVisit.block` satisfies `FanCut s j x y A`.
2. In a `FewestSplits` stack, the outer crossing `j` cannot split across any
   other ray `m`.
3. Compacting `ReturnVisit.block` beside `x` via `FanCut.compact` yields a
   valid `TunnelWallOrder` `z` with no new splits (`splits z ≤ splits s`), and
   under `FewestSplits s` preserves `FewestSplits z`, `splits z = splits s`,
   and the exact split relation. -/

namespace MapFolding.RayDiagram.Sweep.Packed

open GluingCandidate TunnelWallOrder RayParity

variable {w : List Junction} {first : Bool} {s : TunnelWallOrder first w.get}
    {a b c u v x y : Column w} {i j k m jL jR : Fin w.length}
    {r : Column w → Column w}

local instance decidableSplitRR (s : TunnelWallOrder first w.get) (i j : Fin w.length) :
    Decidable (Split s i j) := by
  unfold Split Inner InsideTunnel
  infer_instance

namespace ReturnVisit

/-- The shade-defined block of a `ReturnVisit` forms a `FanCut` across the
outer crossing `j`, with stationary anchor `x` and moving contact `y`. -/
theorem fanCut (h : ReturnVisit s r jL jR j i x y u v) (F : Zones s r) :
    FanCut s j x y (block s r jL jR) := by
  have hfixed : ¬ block s r jL jR x := fun mx => h.x_root_ne (h.block_root mx)
  have hmoving : block s r jL jR y := mem_block_of_inVisit h.y_in
  have hne : r x ≠ r y := by rw [h.y_root]; exact h.x_root_ne
  have hflank : ∀ ⦃a : Column w⦄, block s r jL jR a →
      (wallAt s false x < wallAt s false y → wallAt s true x < wallAt s false a) ∧
      (wallAt s false y < wallAt s false x → wallAt s true a < wallAt s false x) :=
    fun _ ma => F.flank hne ((h.block_root ma).trans h.y_root.symm)
  have hbridge : ∀ ⦃k : Fin w.length⦄ ⦃u' v' : Column w⦄,
      Ends k u' v' → ¬ block s r jL jR u' → block s r jL jR v' →
      k.val % 2 = j.val % 2 ∧ (w.get k).switchWalls = true ∧
        Under s u' x ∧ Under s v' y := by
    intro k u' v' ek nu mv
    obtain ⟨hk, hvy, hux⟩ := h.block_exit F ek.reverse mv nu
    rcases hk with rfl | sp
    · exact ⟨rfl, h.split.2.1, hux, hvy⟩
    · exact ⟨sp.2.2.1, sp.1, hux, hvy⟩
  have hsplit : ∀ ⦃k : Fin w.length⦄, Split s k j →
      (block s r jL jR k.castSucc ↔ ¬ block s r jL jR k.succ) := by
    intro k sp
    have pair : (Inner s k.castSucc x ∧ Inner s k.succ y) ∨
        (Inner s k.castSucc y ∧ Inner s k.succ x) := by
      rcases h.endsJ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact sp.2.2.2
      · exact sp.2.2.2.symm
    rcases pair with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · obtain ⟨m2, n1⟩ := h.block_exit_of_split F (.inr ⟨rfl, rfl⟩) (.inr sp) (.inr h2) (.inr h1)
      exact iff_of_false n1 (not_not.mpr m2)
    · obtain ⟨m1, n2⟩ := h.block_exit_of_split F (.inl ⟨rfl, rfl⟩) (.inr sp) (.inr h1) (.inr h2)
      exact iff_of_true m1 n2
  exact ⟨h.endsJ, h.split.2.1, hfixed, hmoving, hflank, hbridge, hsplit⟩

/-- In a minimum-split stack, the outer crossing `j` of a `ReturnVisit`
cannot split across any ray `m`. -/
theorem not_split (h : ReturnVisit s r jL jR j i x y u v) (F : Zones s r)
    (minim : FewestSplits s) (m : Fin w.length) : ¬ Split s j m :=
  (h.fanCut F).not_split minim m

/-- Compacting the return-visit block beside `x` produces a valid stack with no
new splits (`splits z ≤ splits s`) and with `j` splitting across no ray. -/
theorem compact (h : ReturnVisit s r jL jR j i x y u v) (F : Zones s r) :
    ∃ z : TunnelWallOrder first w.get,
      BlockInsertion s (block s r jL jR) (slot s y x) z.wallRank ∧
      Retained s (block s r jL jR) z.wallRank ∧
      (∀ ⦃k m⦄, Split z k m → Split s k m) ∧
      splits z ≤ splits s ∧
      (∀ m, ¬ Split z j m) := by
  have fc := h.fanCut F
  obtain ⟨z, ins, keep⟩ := fc.compact
  have hsub : ∀ ⦃k m⦄, Split z k m → Split s k m := fun _ _ sp => fc.split_before ins keep sp
  have hle : splits z ≤ splits s := by
    unfold splits
    apply Finset.card_le_card
    exact fun _ hp => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsub (Finset.mem_filter.mp hp).2⟩
  exact ⟨z, ins, keep, hsub, hle, fun _ sp => fc.not_split_after ins sp⟩

/-- Under `FewestSplits s`, compacting the return-visit block beside `x` yields
a minimum-split stack `z` with the same split count and exact same split pairs. -/
theorem compact_fewestSplits (h : ReturnVisit s r jL jR j i x y u v) (F : Zones s r)
    (minim : FewestSplits s) :
    ∃ z : TunnelWallOrder first w.get,
      BlockInsertion s (block s r jL jR) (slot s y x) z.wallRank ∧
      Retained s (block s r jL jR) z.wallRank ∧
      FewestSplits z ∧
      splits z = splits s ∧
      (∀ k m, Split z k m ↔ Split s k m) ∧
      (∀ m, ¬ Split z j m) := by
  obtain ⟨z, ins, keep, hsub, hle, hno⟩ := h.compact F
  have heq : splits z = splits s := le_antisymm hle (minim z)
  have hmin : FewestSplits z := fun t => heq ▸ minim t
  have hiff : ∀ k m, Split z k m ↔ Split s k m := by
    have hset :
        (Finset.univ.filter fun p : Fin w.length × Fin w.length => Split z p.1 p.2) =
        (Finset.univ.filter fun p : Fin w.length × Fin w.length => Split s p.1 p.2) := by
      apply Finset.eq_of_subset_of_card_le
      · exact fun _ hp => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsub (Finset.mem_filter.mp hp).2⟩
      · exact heq.ge
    intro k m
    have hmem : (k, m) ∈ Finset.univ.filter (fun p : Fin w.length × Fin w.length => Split z p.1 p.2) ↔
        (k, m) ∈ Finset.univ.filter (fun p : Fin w.length × Fin w.length => Split s p.1 p.2) := by
      rw [hset]
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hmem
  exact ⟨z, ins, keep, hmin, heq, hiff, hno⟩

end ReturnVisit

/-- For consecutive zone crossings `j < i` with `i` terminal and `Split s i j`,
the outer crossing `j` cannot split across any ray in a minimum-split stack. -/
theorem FewestSplits.not_split_of_left_return (minim : FewestSplits s) (F : Zones s r)
    (cc : ConsecutiveCrossings r j i) (sp : Split s i j) (term : TerminalRay s i)
    (m : Fin w.length) : ¬ Split s j m :=
  (ReturnVisit.of_left cc sp term).not_split F minim m

/-- For consecutive zone crossings `i < j` with `i` terminal and `Split s i j`,
the outer crossing `j` cannot split across any ray in a minimum-split stack. -/
theorem FewestSplits.not_split_of_right_return (minim : FewestSplits s) (F : Zones s r)
    (cc : ConsecutiveCrossings r i j) (sp : Split s i j) (term : TerminalRay s i)
    (m : Fin w.length) : ¬ Split s j m :=
  (ReturnVisit.of_right cc sp term).not_split F minim m

/-- Compacted minimum-split stack for a left return (`j < i`, `i` terminal, `Split s i j`). -/
theorem FewestSplits.compact_of_left_return (minim : FewestSplits s) (F : Zones s r)
    (cc : ConsecutiveCrossings r j i) (sp : Split s i j) (term : TerminalRay s i) :
    ∃ z : TunnelWallOrder first w.get,
      BlockInsertion s (ReturnVisit.block s r j i) (slot s j.succ j.castSucc) z.wallRank ∧
      Retained s (ReturnVisit.block s r j i) z.wallRank ∧
      FewestSplits z ∧
      splits z = splits s ∧
      (∀ k m, Split z k m ↔ Split s k m) ∧
      (∀ m, ¬ Split z j m) :=
  (ReturnVisit.of_left cc sp term).compact_fewestSplits F minim

/-- Compacted minimum-split stack for a right return (`i < j`, `i` terminal, `Split s i j`). -/
theorem FewestSplits.compact_of_right_return (minim : FewestSplits s) (F : Zones s r)
    (cc : ConsecutiveCrossings r i j) (sp : Split s i j) (term : TerminalRay s i) :
    ∃ z : TunnelWallOrder first w.get,
      BlockInsertion s (ReturnVisit.block s r i j) (slot s j.castSucc j.succ) z.wallRank ∧
      Retained s (ReturnVisit.block s r i j) z.wallRank ∧
      FewestSplits z ∧
      splits z = splits s ∧
      (∀ k m, Split z k m ↔ Split s k m) ∧
      (∀ m, ¬ Split z j m) :=
  (ReturnVisit.of_right cc sp term).compact_fewestSplits F minim

end MapFolding.RayDiagram.Sweep.Packed
