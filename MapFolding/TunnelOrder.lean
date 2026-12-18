import MapFolding.Junction
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Fin

/-! The tunnel intervals in a valid static stack are laminar. The four
junction types determine how consecutive tunnels meet in that order. -/

namespace MapFolding

/-- The lower and upper walls of a tunnel in the stack. -/
def tunnel {n : Nat} (rank : Ranking n) (j : Fin n) : Nat × Nat :=
  let a := (rank (0, j)).val
  let b := (rank (1, j)).val
  (min a b, max a b)

def BelowTunnel (a b : Nat × Nat) : Prop := a.2 < b.1

def InsideTunnel (a b : Nat × Nat) : Prop := b.1 < a.1 ∧ a.2 < b.2

/-- At an east junction the next tunnel is inside the current one. West
reverses this relation. North and south give disjoint intervals. -/
def LocalTunnelOrder (k : Junction) (l r : Nat × Nat) : Prop :=
  match k with
  | .north | .south => BelowTunnel l r ∨ BelowTunnel r l
  | .east => InsideTunnel r l
  | .west => InsideTunnel l r

theorem ValidStack.consecutive_tunnels {n : Nat} {mv : Assignment (n + 1)}
    {rank : Ranking (n + 1)} (valid : ValidStack mv rank) (j : Fin n)
    {k : Junction} (label : (mv.incident j).junction = some k) :
    LocalTunnelOrder k (tunnel rank j.castSucc) (tunnel rank j.succ) := by
  let a := (rank (0, j.castSucc)).val
  let b := (rank (0, j.succ)).val
  let c := (rank (1, j.castSucc)).val
  let d := (rank (1, j.succ)).val
  let even := decide (j.val % 2 = 0)
  have ranks_ne {x y : Cell (n + 1)} (ne : x ≠ y) : (rank x).val ≠ (rank y).val :=
    fun h => ne (valid.1 x y (Fin.ext h))
  have cols : j.castSucc ≠ j.succ := by
    intro h
    have eq := congrArg Fin.val h
    change j.val = j.val + 1 at eq
    omega
  have ab : a ≠ b := ranks_ne (by simpa using cols)
  have ac : a ≠ c := ranks_ne (by simp)
  have bd : b ≠ d := ranks_ne (by simp)
  have cd : c ≠ d := ranks_ne (by simpa using cols)
  have labels : (⟨decide (a < b) == even, decide (d < c) == even,
      decide (d < b) == even, decide (a < c) == even⟩ : IncidentLabels) =
      k.labels (mv.seam j.castSucc) :=
    (valid.incident_labels j).symm.trans (IncidentLabels.encode_decode label).symm
  change LocalTunnelOrder k (min a c, max a c) (min b d, max b d)
  cases k <;> cases west : mv.seam j.castSucc <;> cases parity : even <;>
    simp [Junction.labels, west, parity] at labels <;>
    simp only [LocalTunnelOrder, BelowTunnel, InsideTunnel, Nat.min_def, Nat.max_def] <;>
    repeat' first | split | omega

/-- Noncrossing seam creases make distinct tunnel intervals disjoint or
properly nested, irrespective of the junctions between their columns. -/
theorem ValidStack.tunnels_laminar {n : Nat} {mv : Assignment n} {rank : Ranking n}
    (valid : ValidStack mv rank) {i j : Fin n} (different : i ≠ j) :
    BelowTunnel (tunnel rank i) (tunnel rank j) ∨
      BelowTunnel (tunnel rank j) (tunnel rank i) ∨
      InsideTunnel (tunnel rank i) (tunnel rank j) ∨
      InsideTunnel (tunnel rank j) (tunnel rank i) := by
  have noCross := valid.2.2 (.seam i) (.seam j) rfl
  let a := (rank (0, i)).val
  let b := (rank (1, i)).val
  let c := (rank (0, j)).val
  let d := (rank (1, j)).val
  have ranks_ne {x y : Cell n} (ne : x ≠ y) : (rank x).val ≠ (rank y).val :=
    fun eq => ne (valid.1 x y (Fin.ext eq))
  have ab : a ≠ b := ranks_ne (by simp)
  have cd : c ≠ d := ranks_ne (by simp)
  have ac : a ≠ c := ranks_ne (by simpa using different)
  have bd : b ≠ d := ranks_ne (by simpa using different)
  have ad : a ≠ d := ranks_ne (by simp)
  have bc : b ≠ c := ranks_ne (by simp)
  change ¬ Alternates a b c d at noCross
  change BelowTunnel (min a b, max a b) (min c d, max c d) ∨
      BelowTunnel (min c d, max c d) (min a b, max a b) ∨
      InsideTunnel (min a b, max a b) (min c d, max c d) ∨
      InsideTunnel (min c d, max c d) (min a b, max a b)
  by_cases h₁ : a ≤ b <;> by_cases h₂ : c ≤ d <;>
    simp [BelowTunnel, InsideTunnel, Alternates, Nat.min_def, Nat.max_def, h₁, h₂] at noCross ⊢ <;>
    omega

/-- Any two tunnels containing the same tunnel are comparable by
containment. -/
theorem ValidStack.tunnel_containers_chain {n : Nat} {mv : Assignment n} {rank : Ranking n}
    (valid : ValidStack mv rank) {i a b : Fin n}
    (inA : InsideTunnel (tunnel rank i) (tunnel rank a))
    (inB : InsideTunnel (tunnel rank i) (tunnel rank b)) :
    a = b ∨ InsideTunnel (tunnel rank a) (tunnel rank b) ∨ InsideTunnel (tunnel rank b) (tunnel rank a) := by
  by_cases eq : a = b
  · exact Or.inl eq
  · have endpoints : (tunnel rank i).1 ≤ (tunnel rank i).2 := min_le_max
    rcases valid.tunnels_laminar eq with ab | ba | nested
    · exact (inB.1.not_ge (endpoints.trans (inA.2.le.trans ab.le))).elim
    · exact (inA.1.not_ge (endpoints.trans (inB.2.le.trans ba.le))).elim
    · exact Or.inr nested

/-- A tunnel contained in another tunnel has a unique immediate
container in the stack. -/
theorem ValidStack.existsUnique_tunnel_parent {n : Nat} {mv : Assignment n} {rank : Ranking n}
    (valid : ValidStack mv rank) (i : Fin n)
    (hasContainer : ∃ j, InsideTunnel (tunnel rank i) (tunnel rank j)) :
    ∃! parent, InsideTunnel (tunnel rank i) (tunnel rank parent) ∧
      ∀ j, InsideTunnel (tunnel rank i) (tunnel rank j) →
        j = parent ∨ InsideTunnel (tunnel rank parent) (tunnel rank j) := by
  classical
  let containers := Finset.univ.filter (fun j : Fin n => InsideTunnel (tunnel rank i) (tunnel rank j))
  have mem {j : Fin n} : j ∈ containers ↔ InsideTunnel (tunnel rank i) (tunnel rank j) := by
    simp [containers]
  obtain ⟨j, inside⟩ := hasContainer
  obtain ⟨parent, parentMem, maximal⟩ :=
    Finset.exists_max_image containers (fun j => (tunnel rank j).1) ⟨j, mem.mpr inside⟩
  have atParent := mem.mp parentMem
  have least (j : Fin n) (atJ : InsideTunnel (tunnel rank i) (tunnel rank j)) :
      j = parent ∨ InsideTunnel (tunnel rank parent) (tunnel rank j) := by
    rcases valid.tunnel_containers_chain atParent atJ with eq | contains | smaller
    · exact Or.inl eq.symm
    · exact Or.inr contains
    · exact (smaller.1.not_ge (maximal j (mem.mpr atJ))).elim
  refine ⟨parent, ⟨atParent, least⟩, ?_⟩
  intro other property
  rcases least other property.1 with eq | contains
  · exact eq
  · rcases property.2 parent atParent with eq | smaller
    · exact eq.symm
    · exact (lt_asymm contains.1 smaller.1).elim

end MapFolding
