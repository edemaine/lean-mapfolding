import MapFolding.PackedTurnFace
import MapFolding.PackedTurnLayout

/-! Reinserting an extreme block of visits at an inward turn removes
a strict containment and creates none. -/

namespace MapFolding.RayDiagram.Sweep.Packed.TurnSlice

open GluingCandidate TunnelWallOrder RayParity

variable {w : List Junction} {first : Bool} {s z : TunnelWallOrder first w.get}
    {u v a b : Column w} {j : Fin w.length} {A : Column w → Prop} {D : Bool}

/-- After the move, every stationary container of a moving column
strictly contained the entire turn before the move. -/
private theorem old_container (ins : BlockInsertion s A (turnSlot s u D) z.wallRank)
    (ma : A a) (nb : ¬ A b) (ab : Inner z a b) : Inner s u b := by
  have lo := (ins.cross nb ma false false).mp ab.1
  have hi := (ins.reverse ma nb true true).mp ab.2
  by_cases eq : u = b
  · subst b
    cases D <;> simp only [turnSlot, Bool.false_eq_true, ite_false, ite_true] at lo hi <;> omega
  have nlo := wall_diff s eq D false
  have nhi := wall_diff s eq D true
  apply (wall_inside_iff s u b D).mp
  left
  cases D <;> simp only [turnSlot, Bool.false_eq_true, ite_false, ite_true] at lo hi <;> omega

private theorem subset (h : TurnSlice s j u v D A)
    (ins : BlockInsertion s A (turnSlot s u D) z.wallRank) (keep : Retained s A z.wallRank)
    (ab : Inner z a b) : Inner s a b := by
  by_cases ma : A a <;> by_cases mb : A b
  · exact ⟨(keep (iff_of_true mb ma) false false).mp ab.1,
      (keep (iff_of_true ma mb) true true).mp ab.2⟩
  · exact (h.inside ma).trans (old_container ins ma mb ab)
  · have lo := (ins.reverse mb ma false false).mp ab.1
    have hi := (ins.cross ma mb true true).mp ab.2
    have ord : wallAt s false a < wallAt s true a := s.ordered a
    omega
  · exact (ins.inner ma mb).mp ab

/-- No nonempty extreme group at a turn survives minimal nesting. -/
theorem impossible (h : TurnSlice s j u v D A) (minim : MinimalContainments s)
    (ma : A a) : False := by
  obtain ⟨r, ins, keep⟩ := insert_exists s A (turnSlot s u D)
  have face : Face A r := fun _ _ ne pg l r cr => h.stationary_bridge_noncross ins ne pg l r cr
  obtain ⟨z, eq⟩ := h.layout ins keep face
  subst r
  have au := minim z (fun _ _ ab => h.subset ins keep ab) (h.inside ma)
  have uu := old_container ins ma h.out au
  exact uu.asymm uu

end MapFolding.RayDiagram.Sweep.Packed.TurnSlice
