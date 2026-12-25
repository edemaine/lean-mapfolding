import MapFolding.PackedOpenVisit
import MapFolding.PackedReturnRestriction
import MapFolding.PackedZoneCompact
import MapFolding.PackedZoneDescent

/-! No junction between zones belongs to the closed interval of a split
pair in a stack minimizing the number of splits. In particular every such
interval stays entirely within one visit to an outermost tunnel. -/

namespace MapFolding.RayDiagram.Sweep.Packed

open GluingCandidate TunnelWallOrder RayParity

variable {w : List Junction} {first : Bool} {s : TunnelWallOrder first w.get}
    {i j k : Fin w.length} {r : Column w → Column w}

/-- Compact the returning visit and give its moving block the label of
the fixed contact. -/
theorem ReturnVisit.absorbable {jL jR : Fin w.length} {x y u v : Column w}
    (h : ReturnVisit s r jL jR j i x y u v) (F : Zones s r)
    (minim : FewestSplits s) : Absorbable s r j := by
  obtain ⟨z,ins,_,best,_,eq,_⟩ := h.compact_fewestSplits F minim
  have ne : r x ≠ r y := by rw [h.y_root]; exact h.x_root_ne
  obtain ⟨q,G,rem⟩ := (h.fanCut F).rezone F ne
    (fun _ ma => (h.block_root ma).trans h.y_root.symm) ins
  exact ⟨z,q,G,best,eq,rem⟩

/-- If the terminal neighbour is not a descendant, strict insertion
would save a split. In the remaining case neutral insertion applies. -/
theorem zoneMoves (first : Bool) (w : List Junction) : ZoneMoves first w := by
  intro s r i j k F minim kj term adj
  rcases adj with cc | cc
  · by_cases ij : Split s i j
    · exact (ReturnVisit.of_left cc ij term).absorbable F minim
    · exact ((F.terminal_of_open_left minim cc term ij).2 k kj).elim
  · by_cases ij : Split s i j
    · exact (ReturnVisit.of_right cc ij term).absorbable F minim
    · exact ((F.terminal_of_open_right minim cc term ij).2 k kj).elim

theorem Zones.not_spanned (F : Zones s r) (minim : FewestSplits s)
    (cr : RootCrossing r j) : ¬ Spanned s j :=
  (zoneMoves first w).not_spanned F minim cr

theorem Forest.crossing_unspanned (F : Forest s r) (minim : FewestSplits s)
    (cr : RootCrossing r j) : ¬ Spanned s j :=
  F.zones.not_spanned minim cr

theorem Forest.noLeftReturn (F : Forest s r) (minim : FewestSplits s) :
    NoLeftReturn s r :=
  fun _ _ cc => (zoneMoves first w).no_split F.zones minim cc.2.1

theorem Forest.noRightReturn (F : Forest s r) (minim : FewestSplits s) :
    NoRightReturn s r :=
  fun _ _ cc => (zoneMoves first w).no_split F.zones minim cc.2.2.1

/-- Any split pair and every column between its steps belong to one
zone, including both ends of both rays. -/
theorem Zones.split_interval (F : Zones s r) (minim : FewestSplits s) (ij : Split s i j)
    {a b : Column w} (lo : min i.val j.val ≤ a.val) (ab : a.val ≤ b.val)
    (hi : b.val ≤ max i.val j.val + 1) : r a = r b := by
  apply Forest.same_root_of_no_crossing _ ab
  intro k ak kb cr
  exact F.not_spanned minim cr ⟨i,j,ij,by unfold Straddles; omega⟩

/-- In a minimum-split stack, every split interval lies under a
single enclosing column. -/
theorem FewestSplits.split_enclosure (minim : FewestSplits s) (ij : Split s i j) :
    ∃ g : Column w, ∀ a : Column w, min i.val j.val ≤ a.val →
      a.val ≤ max i.val j.val + 1 → Under s a g := by
  obtain ⟨r,F⟩ := forest_exists s
  refine ⟨r i.castSucc,fun a lo hi => ?_⟩
  have eq : r a = r i.castSucc := by
    rcases le_total a.val i.castSucc.val with le | le
    · exact F.zones.split_interval minim ij lo le (by simp; omega)
    · exact (F.zones.split_interval minim ij (by simp) le hi).symm
  rw [← eq]
  exact F.under a

open List in
theorem FewestSplits.fork_same_root {s : TunnelWallOrder false w.get}
    (minim : FewestSplits s) (F : Forest s r) (bad : ¬ ForkFree s)
    (reduced : TurnContraction.NoEqualTurnPair w) (noEW : ¬ [.east, .west] <:+: w) :
    ∃ i m k : Fin w.length, i ∈ guardedRays w ∧ m ∈ guardedRays w ∧ k ∈ guardedRays w ∧
      i.val < m.val ∧ m.val < k.val ∧
      (∀ a : Fin w.length, i.val ≤ a.val → a.val ≤ k.val → ¬ RootCrossing r a) ∧
      (∀ c : Column w, i.val ≤ c.val → c.val ≤ k.val + 1 → r c = r i.castSucc) := by
  refine (minim.fork_return_or_same_root F bad reduced noEW).resolve_left ?_
  rintro ⟨⟨_,_,cc,sp⟩,_⟩
  exact F.noLeftReturn minim cc sp

open List in
theorem solveWordCached_of_root_cuts {s : TunnelWallOrder false w.get}
    (minim : FewestSplits s) (F : Forest s r)
    (head : w.head?.any Junction.switchWalls = true)
    (tail : w.getLast?.any Junction.switchWalls = true)
    (reduced : TurnContraction.NoEqualTurnPair w) (noEW : ¬ [.east, .west] <:+: w)
    (sep : ∀ i m k : Fin w.length, i ∈ guardedRays w → m ∈ guardedRays w → k ∈ guardedRays w →
      i.val < m.val → m.val < k.val →
      ∃ a : Fin w.length, i.val ≤ a.val ∧ a.val ≤ k.val ∧ RootCrossing r a) :
    solveWordCached w = true :=
  solveWordCached_of_noLeftReturn minim F head tail reduced noEW (F.noLeftReturn minim) sep

end MapFolding.RayDiagram.Sweep.Packed
