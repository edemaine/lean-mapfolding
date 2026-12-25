import MapFolding.PackedRayEscape
import MapFolding.PackedBalance

/-! Reduce the fork obstruction to two rays in runs with no inner
splits. Every column between consecutive rays in such a run is a leaf. -/

namespace MapFolding.RayDiagram.Sweep.Packed

open GluingCandidate TunnelWallOrder RayParity

variable {w : List Junction} {first : Bool} {s : TunnelWallOrder first w.get}
    {a b g : Column w} {i j k : Fin w.length}

/-- A leaf of the split forest. Its incident tunnels need not both
be leaves of the tunnel forest. -/
def TerminalRay (s : TunnelWallOrder first w.get) (i : Fin w.length) :=
  (w.get i).switchWalls = true ∧ ∀ k, ¬ Split s k i

local instance (s : TunnelWallOrder first w.get) (i j : Fin w.length) : Decidable (Split s i j) := by
  unfold Split Inner InsideTunnel
  infer_instance

private theorem terminal_below (ij : Split s i j) :
    ∃ k ∈ subtree s i, Split s k j ∧ TerminalRay s k := by
  have nonempty : (subtree s i).Nonempty :=
    ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,.inl rfl⟩⟩
  let rank (k : Fin w.length) := depth s k.castSucc + depth s k.succ
  obtain ⟨k,m,largest⟩ := Finset.exists_max_image (subtree s i) rank nonempty
  have below := (Finset.mem_filter.mp m).2
  have kj : Split s k j := below.elim (fun e => e.symm ▸ ij) (fun h => h.trans ij)
  refine ⟨k,m,kj,kj.1,?_⟩
  intro l lk
  have li : Split s l i := below.elim (fun e => e ▸ lk) lk.trans
  apply (largest l (Finset.mem_filter.mpr ⟨Finset.mem_univ _,.inr li⟩)).not_gt
  unfold rank
  rcases lk.2.2.2 with ⟨x,y⟩ | ⟨x,y⟩
  · exact Nat.add_lt_add (depth_lt x) (depth_lt y)
  · rw [Nat.add_comm (depth s k.castSucc)]
    exact Nat.add_lt_add (depth_lt x) (depth_lt y)

theorem forkFree_iff_terminal :
    ForkFree s ↔ ∀ ⦃i k j⦄, Split s i j → Split s k j →
      TerminalRay s i → TerminalRay s k → i = k := by
  constructor
  · intro free i k j ij kj left right
    exact by_contra fun ne => (free ij kj ne).elim (right.2 _) (left.2 _)
  intro unique i k j ij kj ne
  by_contra apart
  obtain ⟨a,ma,l,x⟩ := terminal_below ij
  obtain ⟨b,mb,r,y⟩ := terminal_below kj
  have eq := unique l r x y
  subst b
  exact Finset.disjoint_left.mp (disjoint_subtrees ne apart) ma mb

/-- Throughout a terminal run, no ray has a split descendant. -/
theorem TerminalRay.along (h : TerminalRay s i) (minim : FewestSplits s)
    (rays : ∀ k : Fin w.length, min i.val j.val ≤ k.val → k.val ≤ max i.val j.val →
      (w.get k).switchWalls = true) : TerminalRay s j := by
  refine ⟨rays j (by omega) (by omega),?_⟩
  intro k kj
  have child : ∃ l, Split s l i := by
    rcases le_total i.val j.val with lt | lt
    · exact (minim.run lt (fun a _ _ => rays a (by omega) (by omega))).mpr ⟨k,kj⟩
    · exact (minim.run lt (fun a _ _ => rays a (by omega) (by omega))).mp ⟨k,kj⟩
  exact child.elim h.2

theorem TerminalRay.leaf (h : TerminalRay s i) (minim : FewestSplits s)
    (l : Ends i g a) (r : Ends j g b) (ne : i ≠ j) (ray : (w.get j).switchWalls = true) :
    Leaf s g := by
  by_contra nonleaf
  exact ((minim.nonleaf_iff r l ne.symm ray h.1).mp nonleaf).elim h.2

/-- The maximal consecutive block of rays through j, empty at a turn. -/
def rayBlock (w : List Junction) (j : Fin w.length) :=
  Finset.univ.filter fun k : Fin w.length => ∀ a : Fin w.length,
    min j.val k.val ≤ a.val → a.val ≤ max j.val k.val → (w.get a).switchWalls = true

theorem FewestSplits.fork_cost (minim : FewestSplits s)
    (ij : Split s i j) (kj : Split s k j) (ne : i ≠ k) :
    (rayBlock w j).card < splits s := by
  let pairs := Finset.univ.filter fun p : Fin w.length × Fin w.length => Split s p.1 p.2
  have subset : rayBlock w j ⊆ pairs.image Prod.snd := by
    intro a m
    have rays := (Finset.mem_filter.mp m).2
    have child : ∃ b, Split s b a := by
      rcases le_total j.val a.val with lt | lt
      · exact (minim.run lt (fun x _ _ => rays x (by omega) (by omega))).mp ⟨i,ij⟩
      · exact (minim.run lt (fun x _ _ => rays x (by omega) (by omega))).mpr ⟨i,ij⟩
    obtain ⟨b,ba⟩ := child
    exact Finset.mem_image.mpr ⟨(b,a),Finset.mem_filter.mpr ⟨Finset.mem_univ _,ba⟩,rfl⟩
  apply lt_of_le_of_lt (Finset.card_le_card subset)
  change (pairs.image Prod.snd).card < pairs.card
  refine lt_of_le_of_ne Finset.card_image_le ?_
  intro eq
  have inj := Finset.card_image_iff.mp eq
  have l : (i,j) ∈ pairs := Finset.mem_filter.mpr ⟨Finset.mem_univ _,ij⟩
  have r : (k,j) ∈ pairs := Finset.mem_filter.mpr ⟨Finset.mem_univ _,kj⟩
  exact ne (congrArg Prod.fst (inj l r rfl))

/-- A single inexpensive witness can rule out forks in a minimizer,
even when the witness does not satisfy the span tests. -/
theorem exists_free_of_run_bound (old : TunnelWallOrder first w.get)
    (small : ∀ j : Fin w.length, (w.get j).switchWalls = true →
      splits old ≤ (rayBlock w j).card) :
    ∃ s : TunnelWallOrder first w.get, ForkFree s := by
  obtain ⟨s,minim⟩ := fewestSplits_exists old
  refine ⟨s,?_⟩
  intro i k j ij kj ne
  exact ((minim.fork_cost ij kj ne).not_ge ((minim old).trans (small j ij.2.1))).elim

open List in
/-- In the remaining case, it is enough to separate terminal rays
under a common outer ray in a stack minimizing the split count. -/
theorem solveAssignment_complete_of_terminal
    (unique : ∀ w : List Junction, w.head? = some .north →
      w.getLast?.any Junction.switchWalls = true → ¬ [.east,.west] <:+: w →
      ∀ s : TunnelWallOrder false w.get, FewestSplits s →
      ∀ ⦃i k j⦄, Split s i j → Split s k j → TerminalRay s i → TerminalRay s k →
        (rayBlock w j).card < splits s → i = k)
    {n : Nat} (mv : Assignment (n+1)) (folded : FlatFoldable mv) :
    solveAssignment mv = true := by
  refine solveAssignment_complete_of_no_forks ?_ mv folded
  intro w head tail noEW old
  obtain ⟨s,minim⟩ := fewestSplits_exists old
  refine ⟨s,forkFree_iff_terminal.mpr ?_⟩
  intro i k j ij kj l r
  exact by_contra fun ne => ne (unique w head tail noEW s minim ij kj l r
    (minim.fork_cost ij kj ne))

end MapFolding.RayDiagram.Sweep.Packed
